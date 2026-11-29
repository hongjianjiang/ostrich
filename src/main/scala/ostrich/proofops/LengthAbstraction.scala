/**
 * This file is part of Ostrich, an SMT solver for strings.
 * Copyright (c) 2024 Philipp Ruemmer. All rights reserved.
 *
 * Redistribution and use in source and binary forms, with or without
 * modification, are permitted provided that the following conditions are met:
 *
 * * Redistributions of source code must retain the above copyright notice, this
 *   list of conditions and the following disclaimer.
 *
 * * Redistributions in binary form must reproduce the above copyright notice, this list of conditions and the following disclaimer in the documentation
 *   and/or other materials provided with the distribution.
 *
 * * Neither the name of the authors nor the names of their
 *   contributors may be used to endorse or promote products derived from this software without specific prior written permission.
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

package ostrich.proofops

import ap.basetypes.IdealInt
import ap.proof.goal.Goal
import ap.theories.{SaturationProcedure, Theory}
import ap.proof.theoryPlugins.Plugin
import ap.terfor.TerForConvenience
import ap.terfor.preds.Atom
import ap.terfor.substitutions.VariableSubst
import ap.terfor.conjunctions.Conjunction
import ap.terfor.linearcombination.LinearCombination

import ostrich.{OstrichStringTheory, OFlags}
import ostrich.automata.{Automaton, AtomicStateAutomaton, AutomataUtils}

/**
 * Saturation procedure to add the length abstraction of regular
 * languages to a proof goal.
 */
class LengthAbstraction (
  val theory : OstrichStringTheory
) extends SaturationProcedure("LengthAbstraction")
     with PropagationSaturationUtils {
  import theory.{_str_len, str_in_re_id, autDatabase}
  import autDatabase.id2Automaton
  import AutomataUtils.findAcceptedWord

  /**
   * (str_in_re_id(x, autId), _str_len(x, y),
   *  lower-bound-on-y, upper-bound-on-y)
   */
  type ApplicationPoint = (Seq[Atom], Atom, IdealInt, Option[IdealInt])

  override def extractApplicationPoints(goal : Goal)
                                             : Iterator[ApplicationPoint] = {
    val predConj =
      goal.facts.predConj
    val strLenMap =
      predConj.positiveLitsWithPred(_str_len).map(a => (a(0), a)).toMap
    val reducer =
      goal.reduceWithFacts

    val reAtoms =
      predConj.positiveLitsWithPred(str_in_re_id)
    // Each membership on its own, and, for a string with several
    // memberships, all of them together: the length abstraction of the
    // product can be much tighter than those of the parts (e.g. lengths
    // <= 120 for an intersection whose parts allow 180 and any length).
    val groups =
      (for (reAtom <- reAtoms) yield Seq(reAtom)) ++
      (for ((_, atoms) <- reAtoms.groupBy(_(0)).toSeq.sortBy(_._1)(goal.order.lcOrdering);
            if atoms.size > 1)
       yield atoms.toSeq)

    for (atoms   <- groups.iterator;
         lenAtom <- strLenMap.get(atoms.head(0)).iterator;
         len     =  lenAtom(1))
    yield (atoms, lenAtom,
           reducer.lowerBound(len).getOrElse(IdealInt.ZERO),
           reducer.upperBound(len))
  }

  private def getAut(reAtom : Atom) : Automaton =
    reAtom.last match {
      case LinearCombination.Constant(IdealInt(id)) =>
        id2Automaton(id).get
      case _ =>
        throw new Exception("could not decode automaton in " + reAtom)
    }

  private def groupAut(atoms : Seq[Atom]) : Automaton =
    atoms match {
      case Seq(reAtom) => getAut(reAtom)
      case _           => AutomataUtils.product(atoms map (getAut(_)))
    }

  private def getSize(atoms : Seq[Atom]) : Int =
    (for (a <- atoms) yield getAutomatonSize(getAut(a))).sum

  override def applicationPriority(goal : Goal,
                                   p    : ApplicationPoint)
                                        : Int =
    p match {
      case (_, _, IdealInt(lb), Some(IdealInt(ub))) if lb == ub =>
        // just a single word length to test
        0
      case (atoms, _, IdealInt(lb), Some(IdealInt(ub))) if ub - lb < 100 =>
        // small range of values to test
        (ub - lb) + getSize(atoms)
      case (atoms, _, _, _) =>
        // the full length abstraction is needed
        500 + getSize(atoms)
    }

  override def handleApplicationPoint(goal : Goal,
                                      p    : ApplicationPoint)
                                           : Seq[Plugin.Action] = {
    val (reAtoms, lenAtom, _, _) = p
    val posAtomsSet = goal.facts.predConj.positiveLitsAsSet

    if ((reAtoms.toSet + lenAtom) subsetOf posAtomsSet) {
      implicit val order = goal.order
      import TerForConvenience._

      val reducer = goal.reduceWithFacts
      val len     = lenAtom(1)
      val aut     = groupAut(reAtoms)

      val lowerNow = reducer.lowerBound(len).getOrElse(IdealInt.ZERO)
      val upperNow = reducer.upperBound(len)

      // For a group of memberships, do not compute the full length
      // abstraction of the product (expensive). Only check whether the
      // product has a word within the current length bounds; if not, close
      // with the memberships, the length atom and the arithmetic facts the
      // bounds come from. The length is still symbolic here, so the axiom
      // covers every length in the bounds at once.
      if (reAtoms.size > 1) {
        val actions =
          if (findAcceptedWord(List(aut), Some(lowerNow.intValueSafe),
                               upperNow.map(_.intValueSafe)).isDefined) {
            List()
          } else {
            val arith = goal.facts.arithConj
            val bounds = if (arith.isTrue) List() else List(arith)
            List(Plugin.CloseByAxiom(reAtoms ++ List(lenAtom) ++ bounds, theory))
          }
        return logSaturation("length abstraction (group)") { actions }
      }

      // we compute new lower and upper bounds, the old bounds might
      // be outdated
      val actions =
      (reducer.lowerBound(len).getOrElse(IdealInt.ZERO),
       reducer.upperBound(len)) match {
        case (IdealInt(lb), Some(IdealInt(ub))) if lb == ub =>
          if (findAcceptedWord(List(aut), lb).isDefined) {
            List()
          } else {
            // contradiction, no word of the required length exists
            assert(lenAtom(1).isConstant)
            List(Plugin.CloseByAxiom(reAtoms ++ List(lenAtom), theory))
          }
        case (IdealInt(lb), Some(IdealInt(ub))) if ub - lb < 100 => {
          // just test each of the possible lengths individually
          val impossibleLengths =
            (for (l <- lb to ub; if findAcceptedWord(List(aut),l).isEmpty)
             yield l).toList
          if (impossibleLengths.isEmpty)
            List()
          else
            List(Plugin.AddAxiom(reAtoms ++ List(lenAtom),
                                 impossibleLengths.map(l(_)) =/=/= len,
                                 theory))
        }
        case _ => {
          val lenAbstraction = aut.getLengthAbstraction
          val lenFor = VariableSubst(0, List(len), order)(lenAbstraction)

          List(Plugin.AddAxiom(reAtoms ++ List(lenAtom), conj(lenFor), theory))
        }
      }

      logSaturation("length abstraction") {
        actions
      }
    } else {
      List()
    }
  }
}

