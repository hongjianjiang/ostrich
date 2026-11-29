/**
 * This file is part of Ostrich, an SMT solver for strings.
 * Copyright (c) 2020 Zhilei Han. All rights reserved.
 * 
 * Redistribution and use in source and binary forms, with or without
 * modification, are permitted provided that the following conditions are met:
 * 
 * * Redistributions of source code must retain the above copyright notice, this
 *   list of conditions and the following disclaimer.
 * 
 * * Redistributions in binary form must reproduce the above copyright notice,
 *   this list of conditions and the following disclaimer in the documentation
 *   and/or other materials provided with the distribution.
 * 
 * * Neither the name of the authors nor the names of their
 *   contributors may be used to endorse or promote products derived from
 *   this software without specific prior written permission.
 * 
 * THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS
 * "AS IS" AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT
 * LIMITED TO, THE IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS
 * FOR A PARTICULAR PURPOSE ARE DISCLAIMED. IN NO EVENT SHALL THE
 * COPYRIGHT HOLDER OR CONTRIBUTORS BE LIABLE FOR ANY DIRECT,
 * INDIRECT, INCIDENTAL, SPECIAL, EXEMPLARY, OR CONSEQUENTIAL DAMAGES
 * (INCLUDING, BUT NOT LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR
 * SERVICES; LOSS OF USE, DATA, OR PROFITS; OR BUSINESS INTERRUPTION)
 * HOWEVER CAUSED AND ON ANY THEORY OF LIABILITY, WHETHER IN CONTRACT,
 * STRICT LIABILITY, OR TORT (INCLUDING NEGLIGENCE OR OTHERWISE)
 * ARISING IN ANY WAY OUT OF THE USE OF THIS SOFTWARE, EVEN IF ADVISED
 * OF THE POSSIBILITY OF SUCH DAMAGE.
 */

package ostrich.preop

import ostrich.automata.{Regex2PFA, PrioStreamingTransducer, PrioAutomaton,
                         StreamingTransducer, TLabelOps, AnchoredLabels}
import StreamingTransducer._
import AnchoredLabels._

import scala.collection.mutable.{HashSet => MHashSet,
                                 LinkedHashSet => MLinkedHashSet,
                                 HashMap => MHashMap,
                                 Stack => MStack,
                                 MultiMap => MMultiMap,
                                 Set => MSet}

import dk.brics.automaton.{Automaton => BAutomaton,
                           State => BState,
                           Transition => BTransition}

object ReplaceAllCGPreOp {

  import Regex2PFA.completeInfo

  def apply(pat : completeInfo, rep : Seq[UpdateOp]) : PreOp = {
    val transducer = buildPSST(pat, rep)
    sys.env.get("OSTRICH_PSST_DOT").foreach { path =>
      java.nio.file.Files.write(
        java.nio.file.Paths.get(path),
        transducer.toDot.getBytes(java.nio.charset.StandardCharsets.UTF_8))
    }
    sys.env.get("OSTRICH_PSST_JSON").foreach { path =>
      val json = anchorPsstJson(transducer)
      java.nio.file.Files.write(
        java.nio.file.Paths.get(path),
        json.getBytes(java.nio.charset.StandardCharsets.UTF_8))
    }
    StreamingTransducerPreOp(transducer)
  }

  /** A lossless, fixed-alphabet export for the one-variable transducers used
   *  by the anchor-3 proof audit. Unsupported updates fail closed. Priorities
   *  are retained, although the Lean check overapproximates all runs. */
  private def anchorPsstJson(t : PrioStreamingTransducer) : String = {
    require(t.numvars == 1)
    type State = PrioStreamingTransducer#State
    case class Row(from : Int, to : Int, kind : String, action : String,
                   updates : String, lo : Int, hi : Int,
                   phase : String, priority : Int) {
      def json : String =
        s"""{"from":$from,"to":$to,"kind":"$kind",""" +
        s""""action":"$action","updates":$updates,"lo":$lo,"hi":$hi,""" +
        s""""phase":"$phase","priority":$priority}"""
    }
    def rawUpdates(ops : Seq[Seq[UpdateOp]]) : String = {
      require(ops.size == 1)
      val entries = ops.head.map {
        case RefVariable(index) => s"""{"kind":"ref","value":$index}"""
        case Offset(index) => s"""{"kind":"offset","value":$index}"""
        case Constant(letter) => s"""{"kind":"constant","value":${letter.toInt}}"""
        case other => throw new IllegalArgumentException(
          "unsupported PSST raw update: " + other)
      }
      entries.mkString("[", ",", "]")
    }
    def action(ops : Seq[Seq[UpdateOp]]) : String = {
      require(ops.size == 1)
      ops.head.toList match {
        case List(RefVariable(0)) => "keep"
        case List(RefVariable(0), Offset(0)) => "copy"
        case List(RefVariable(0), Constant('b')) => "emitB"
        case other => throw new IllegalArgumentException(
          "unsupported PSST output update: " + other)
      }
    }

    val ids = new MHashMap[State, Int]
    val queue = new scala.collection.mutable.Queue[State]
    def id(s : State) : Int = ids.getOrElseUpdate(s, {
      val next = ids.size
      queue.enqueue(s)
      next
    })
    id(t.initialState)
    val rows = new scala.collection.mutable.ArrayBuffer[Row]
    while (queue.nonEmpty) {
      val state = queue.dequeue()
      val from = ids(state)
      val (pre, sigma, post) = t.lblTrans.getOrElse(state,
        (Set.empty[PrioStreamingTransducer#ETransition],
         Set.empty[PrioStreamingTransducer#SigmaTransition],
         Set.empty[PrioStreamingTransducer#ETransition]))
      for ((ops, priority, dest) <- pre.toSeq.sortBy(x => -x._2.toLong))
        rows += Row(from, id(dest), "epsilon", action(ops),
                    rawUpdates(ops), 0, 0,
                    "pre", priority)
      for ((label, ops, priority, dest) <-
           sigma.toSeq.sortBy(x => -x._3.toLong)) {
        val (kind, lo, hi) = label match {
          case NormalLabel((lower, upper)) =>
            ("input", lower.toInt, upper.toInt)
          case BeginAnchor => ("begin", 0, 0)
          case EndAnchor => ("end", 0, 0)
        }
        rows += Row(from, id(dest), kind, action(ops),
                    rawUpdates(ops), lo, hi,
                    "sigma", priority)
      }
      for ((ops, priority, dest) <- post.toSeq.sortBy(x => -x._2.toLong))
        rows += Row(from, id(dest), "epsilon", action(ops),
                    rawUpdates(ops), 0, 0,
                    "post", priority)
    }
    val accepting = t.acceptingStates.toSeq.map { case (state, ops) =>
      val stateId = id(state)
      val update = rawUpdates(Seq(ops))
      (stateId, s"""{"state":$stateId,"updates":$update}""")
    }.sortBy(_._1)
    require(ids.size == t.lblTrans.size)
    s"""{"format":"ostrich-psst-anchor-v2","stateCount":${ids.size},""" +
      s""""initial":0,"accepting":[${accepting.map(_._2).mkString(",")}],""" +
      s""""transitions":[${rows.map(_.json).mkString(",")}] }"""
  }

  def buildPSST(pat : completeInfo, rep : Seq[UpdateOp]) : PrioStreamingTransducer = {
    val (aut, numCap, state2Caps, cap2Init) = pat

    // for each capture group, we have a string variable.
    // Besides, we have a special variable 'res' for the result, indexed by 'numCap'
    val builder = PrioStreamingTransducer.getBuilder(numCap + 1)

    type tranState = PrioStreamingTransducer#State
    type autState = PrioAutomaton.State
    type TLabel = PrioAutomaton.TLabel
    val LabelOps : TLabelOps[TLabel] = AnchoredLabelOps

    // some common update operations
    def nochange(index : Int) : Seq[UpdateOp] = List(RefVariable(index))
    def append_after(index: Int) : Seq[UpdateOp] = List(RefVariable(index), Offset(0))
    def clear : Seq[UpdateOp] = List()
    def single : Seq[UpdateOp] = List(Offset(0))
    val output = List(RefVariable(numCap))

    def updateWithIndex (f: Int => Seq[UpdateOp]) : Seq[Seq[UpdateOp]] = {
      0.to(numCap).map(f)
    }
    def default : Seq[Seq[UpdateOp]] = updateWithIndex(o => nochange(o))
    def only(index: Int, op: Seq[UpdateOp]) : Seq[Seq[UpdateOp]] = 
      updateWithIndex(o => {
        if (o == index) {
          op
        } else {
          nochange(o)
        }
      })

    val sMap = new MHashMap[tranState, autState]
    val sMapRev = new MHashMap[autState, tranState]

    // states of new transducer to be constructed
    val worklist = new MStack[tranState]

    def mapState(s : tranState, q : autState) = {
      sMap += (s -> q)
      sMapRev += (q -> s)
    }

    // creates and adds to worklist any new states if needed
    def getState(as : autState) : tranState = {
      sMapRev.getOrElse(as, {
        val s = builder.getNewState
        mapState(s, as)
        builder.setAccept(s, false, output)
        worklist.push(s)
        s
      })
    }

    val q0 = builder.initialState // q0'
    builder.setAccept(q0, true, output)
    builder.addTransition(q0, LabelOps.sigmaLabel, only(numCap, append_after(numCap)), q0)

    val tranInit = getState(aut.initial)
    builder.addPreETransition(q0, default, tranInit)

    def getOps(current : autState, next: autState) = {
      val caps_activated = state2Caps.getOrElse(next, Set())
      val caps_activated_old = state2Caps.getOrElse(current, Set())

      val ops : Seq[Seq[UpdateOp]] = updateWithIndex {
        index => {
          val is_activated = caps_activated contains index
          val is_activated_old = caps_activated_old contains index
          if (is_activated && is_activated_old) {
            // now check inital states:
            val caps_initials = cap2Init.getOrElse(index, Set())
            val is_initial = caps_initials contains current
            if (is_initial) {
              clear
            } else {
              append_after(index)
            }
          } else {
            // `index` is not relevant here
            nochange(index)
          }
        }
      }
      ops
    }

    // dfs
    while (!worklist.isEmpty) {
      val ts = worklist.pop()
      val as = sMap(ts)

      var priority = Int.MaxValue
      for (trans <- aut.preTran.get(as).iterator; next <- trans) {
        builder.addPreETransition(ts, getOps(as, next), priority, getState(next))
        priority -= 1
      }

      priority = Int.MaxValue
      for (trans <- aut.postTran.get(as).iterator; next <- trans) {
        builder.addPostETransition(ts, getOps(as, next), priority, getState(next))
        priority -= 1
      }

      priority = Int.MaxValue
      for (trans <- aut.sTran.get(as).iterator; (lbl, next) <- trans) {
        builder.addTransition(ts, lbl, getOps(as, next), priority, getState(next))
        priority -= 1
      }
    }

    val (f1, f2) = aut.accepting
    for (s <- f1) {
      val tranEnd = getState(s)
      builder.addPreETransition(tranEnd, updateWithIndex(o => {
        if (o == numCap) {
          List(RefVariable(numCap)) ++ rep
        } else {
          clear
        }
      }), q0)
    }
    for (s <- f2) {
      val tranEnd = getState(s)
      builder.addPreETransition(tranEnd, updateWithIndex(o => {
        if (o == numCap) {
          List(RefVariable(numCap)) ++ rep
        } else {
          clear
        }
      }), q0)
    }
    val tran = builder.getTransducer
    tran
  }
}
