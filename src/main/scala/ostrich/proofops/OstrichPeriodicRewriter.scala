/**
 * This file is part of Ostrich, an SMT solver for strings.
 * Copyright (c) 2026 Oliver Markgraf, Philipp Ruemmer. All rights reserved.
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

package ostrich.proofops

import ostrich._
import ostrich.automata.AutomataUtils

import ap.basetypes.IdealInt
import ap.proof.goal.Goal
import ap.proof.theoryPlugins.Plugin
import ap.terfor.{Term, TerForConvenience}
import ap.terfor.conjunctions.Conjunction
import ap.terfor.linearcombination.LinearCombination
import ap.terfor.preds.Atom

import scala.collection.mutable.{
  ArrayBuffer,
  HashMap => MHashMap,
  HashSet => MHashSet
}

class OstrichPeriodicRewriter(goal : Goal,
                              theory : OstrichStringTheory) {
  import theory.{_str_++, str_contains, str_in_re_id, str_prefixof,
                 str_suffixof, strDatabase, autDatabase}
  import TerForConvenience._

  implicit val order = goal.order

  private val facts      = goal.facts
  private val predConj   = facts.predConj
  private val concatLits = predConj.positiveLitsWithPred(_str_++)
  private val concatPerRes =
    concatLits groupBy (_(2))
  private val regexLitsPerTerm =
    predConj.positiveLitsWithPred(str_in_re_id) groupBy (_(0))

  /**
   * A periodic root together with the goal facts it was derived from.
   * Every rewrite below is only valid under these facts, so they have to
   * be listed as assumptions of the generated axiom.
   */
  private type RootInfo = (Seq[Int], Seq[Conjunction])

  private val rootCache      = new MHashMap[Term, Option[RootInfo]]
  private val rootInProgress = new MHashSet[Term]

  def handleGoal : Seq[Plugin.Action] =
    rewriteNegContains ++ rewriteNegPrefixes ++
      rewriteNegSuffixes ++ rewriteNegEquations

  private def rewriteNegContains : Seq[Plugin.Action] =
    for (lit <- predConj.negativeLitsWithPred(str_contains);
         rootFacts <- samePeriodicRootFacts(lit(0), lit(1)).toSeq;
         act <- rewriteNegContains(lit, rootFacts))
    yield act

  private def rewriteNegContains(lit : Atom,
                                 rootFacts : Seq[Conjunction])
                               : Seq[Plugin.Action] = {
    val builder = new FormulaBuilder(goal, theory)
    builder.addConjunct(
      builder.lengthOfTerm(lit(0)) < builder.lengthOfTerm(lit(1))
    )

    List(
      Plugin.RemoveFacts(!conj(lit)),
      Plugin.AddAxiom(Seq(!conj(lit)) ++ rootFacts, builder.result, theory)
    )
  }

  private def rewriteNegPrefixes : Seq[Plugin.Action] =
    for (lit <- predConj.negativeLitsWithPred(str_prefixof);
         rootFacts <- samePeriodicRootFacts(lit(0), lit(1)).toSeq;
         act <- rewriteNegPrefix(lit, rootFacts))
    yield act

  private def rewriteNegPrefix(lit : Atom,
                               rootFacts : Seq[Conjunction])
                             : Seq[Plugin.Action] = {
    val builder = new FormulaBuilder(goal, theory)
    builder.addConjunct(
      builder.lengthOfTerm(lit(0)) > builder.lengthOfTerm(lit(1))
    )

    List(
      Plugin.RemoveFacts(!conj(lit)),
      Plugin.AddAxiom(Seq(!conj(lit)) ++ rootFacts, builder.result, theory)
    )
  }

  private def rewriteNegSuffixes : Seq[Plugin.Action] =
    for (lit <- predConj.negativeLitsWithPred(str_suffixof);
         rootFacts <- samePeriodicRootFacts(lit(0), lit(1)).toSeq;
         act <- rewriteNegSuffix(lit, rootFacts))
    yield act

  private def rewriteNegSuffix(lit : Atom,
                               rootFacts : Seq[Conjunction])
                             : Seq[Plugin.Action] = {
    val builder = new FormulaBuilder(goal, theory)
    builder.addConjunct(
      builder.lengthOfTerm(lit(0)) > builder.lengthOfTerm(lit(1))
    )

    List(
      Plugin.RemoveFacts(!conj(lit)),
      Plugin.AddAxiom(Seq(!conj(lit)) ++ rootFacts, builder.result, theory)
    )
  }

  private def rewriteNegEquations : Seq[Plugin.Action] =
    for (lc <- facts.arithConj.negativeEqs.toSeq;
         (left, right) <- disequalityTerms(lc).toSeq;
         rootFacts <- samePeriodicRootFacts(left, right).toSeq;
         act <- rewriteNegEquation(lc, left, right, rootFacts))
    yield act

  private def rewriteNegEquation(lc : LinearCombination,
                                 left : Term,
                                 right : Term,
                                 rootFacts : Seq[Conjunction])
                               : Seq[Plugin.Action] = {
    val disequality = conj(lc =/= 0)
    val builder = new FormulaBuilder(goal, theory)
    builder.addConjunct(
      builder.lengthOfTerm(left) =/= builder.lengthOfTerm(right)
    )

    List(
      Plugin.RemoveFacts(disequality),
      Plugin.AddAxiom(Seq(disequality) ++ rootFacts, builder.result, theory)
    )
  }

  private def disequalityTerms(lc : LinearCombination) : Option[(Term, Term)] =
    lc match {
      case Seq((IdealInt.ONE, left), (IdealInt.MINUS_ONE, right)) =>
        Some((left, right))
      case Seq((IdealInt.MINUS_ONE, left), (IdealInt.ONE, right)) =>
        Some((left, right))
      case _ =>
        None
    }

  /**
   * If both terms have the same periodic root, return the facts from which
   * the two roots were derived.
   */
  private def samePeriodicRootFacts(left : Term, right : Term)
                                   : Option[Seq[Conjunction]] =
    for ((leftRoot, leftFacts) <- termPeriodicRoot(left);
         (rightRoot, rightFacts) <- termPeriodicRoot(right);
         if leftRoot == rightRoot)
    yield (leftFacts ++ rightFacts).distinct

  private def termPeriodicRoot(term : Term) : Option[RootInfo] =
    rootCache.get(term) match {
      case Some(root) =>
        root
      case None if rootInProgress(term) =>
        None
      case None =>
        rootInProgress += term
        val root =
          try {
            computeTermPeriodicRoot(term)
          } finally {
            rootInProgress -= term
          }
        rootCache.put(term, root)
        root
    }

  private def computeTermPeriodicRoot(term : Term) : Option[RootInfo] = {
    val roots = new ArrayBuffer[RootInfo]

    // A string literal is its own justification: the term is a constant.
    strDatabase.term2List(term) match {
      case Some(word) if word.nonEmpty =>
        roots += ((AutomataUtils.primitiveRoot(word), List()))
      case _ =>
    }

    for (lit <- regexLitsPerTerm.getOrElse(term, Vector.empty);
         root <- autDatabase.periodicRoot(lit(1).constant.intValueSafe))
      roots += ((root, List(conj(lit))))

    for (lit <- concatPerRes.getOrElse(term, Vector.empty);
         (leftRoot, leftFacts) <- termPeriodicRoot(lit(0));
         (rightRoot, rightFacts) <- termPeriodicRoot(lit(1));
         if leftRoot == rightRoot)
      roots += ((leftRoot, conj(lit) +: (leftFacts ++ rightFacts)))

    commonRoot(roots)
  }

  /**
   * All sources have to agree on the root, as before. Any single source
   * justifies the root, so the facts of the first one are returned.
   */
  private def commonRoot(roots : Seq[RootInfo]) : Option[RootInfo] =
    roots.headOption.filter { case (root, _) => roots.forall(_._1 == root) }
}
