-- Prove2me | solution 1 for ErdosProblems.Erdos257.PaperCompleteR7.displacement_le_two_mul_binary
-- status  : ACCEPTED   (prove)
-- author  : @willcook
-- created : 2026-09-25T00:28:03.106716+00:00
-- url     : https://prove2.me/submissions/9bae2a72-7446-4b6a-84e8-d93b92ab1ccf

import Definitions.hex_bb.hex_ae.Def_Erdos249257_TotientTailPeriodKiller
import Definitions.hex_6b.hex_8b.Def_Erdos249257_CarrySurvivorExtinction
import Definitions.hex_6a.hex_a1.Def_Erdos249257_LcmConeFlatness
import Definitions.hex_8d.hex_37.Def_Erdos249257_LcmConeNonflat
import Definitions.hex_bc.hex_33.Def_Erdos249257_SternBrocotRunGeometry
import Definitions.hex_22.hex_e3.Def_Erdos249257_CertificateKernel
import Definitions.hex_f6.hex_93.Def_Erdos249257_GenericTailOrbitRigidity
import Definitions.hex_72.hex_5d.Def_Erdos249257_GreedyAchievementSet
import Definitions.hex_e8.hex_1b.Def_Erdos249257_RationalSupportCarrySkeleton
import Definitions.hex_02.hex_34.Def_Erdos249257_ReciprocalSupportIrrationality
import Definitions.hex_f8.hex_1e.Def_Erdos249257_AllBaseReciprocalSupportIrrationality
import Definitions.hex_69.hex_00.Def_ErdosProblems_Erdos257_PaperCompleteR7_Displacement
import Theorems.hex_5f.hex_1a.Thm_Erdos249257_shiftedRadixSupportAtom_sub_zero_le_two_mul_binary_sub_zero
import Theorems.hex_70.hex_42.Thm_Erdos249257_summable_shiftedRadixSupportAtom
import Theorems.hex_5f.hex_0a.Thm_Erdos249257_summable_shiftedSupportAtom
import Theorems.hex_f4.hex_8d.Thm_Erdos249257_tsum_shiftedRadixSupportAtom_zero
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Order.Antidiag.Prod
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.NumberTheory.TsumDivisorsAntidiagonal
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Set
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.GDelta.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Perfect

/-!
# Infinite displacement and the exact arithmetic consumer

Compiled R7 proof candidates against the supplied Lean 4.29.1 tree.
Unlike the already supplied finite rational tail-budget draft, this file
uses the actual infinite real support series. All summability hypotheses
needed to interchange infinite sums are proved from the existing library.

The arithmetic endgame reuses RadixCloseReturn's general
close-return consumer, translated into displacement notation. No reciprocal-
summability hypothesis is added or removed from that consumer. The ordinary
positive-cover and mixed-support arguments must still establish its analytic
input. No admission, new axiom, or parent claim is used.
-/

noncomputable section

namespace ErdosProblems.Erdos257.PaperCompleteR7
open Erdos257PeriodNoncollapse Filter Set
end ErdosProblems.Erdos257.PaperCompleteR7

open Erdos257PeriodNoncollapse Filter Set
open ErdosProblems in
open ErdosProblems.Erdos257 in
open ErdosProblems.Erdos257.PaperCompleteR7 in
theorem solution (b : ℕ) (A : Set ℕ) (N : ℕ)
    (hb : 2 ≤ b) : displacement b A N ≤ 2 * displacement 2 A N := by
  have hrN := Erdos249257.summable_shiftedRadixSupportAtom b A N hb
  have hr0 := Erdos249257.summable_shiftedRadixSupportAtom b A 0 hb
  have hbinN := Erdos249257.summable_shiftedSupportAtom A N
  have hbin0 := Erdos249257.summable_shiftedSupportAtom A 0
  have hsumle := Summable.tsum_le_tsum
    (fun d => Erdos249257.shiftedRadixSupportAtom_sub_zero_le_two_mul_binary_sub_zero b A N d hb)
    (hrN.sub hr0) ((hbinN.sub hbin0).mul_left 2)
  rw [hrN.tsum_sub hr0, (hbinN.sub hbin0).tsum_mul_left,
    hbinN.tsum_sub hbin0, Erdos249257.tsum_shiftedRadixSupportAtom_zero] at hsumle
  have heq : ∀ K, (∑' d, Erdos249257.shiftedRadixSupportAtom 2 A K d) =
      ∑' d, Erdos249257.shiftedSupportAtom A K d := by
    intro K
    apply tsum_congr
    intro d
    classical
    by_cases hd : d ∈ A <;>
      simp [Erdos249257.shiftedRadixSupportAtom, Erdos249257.shiftedSupportAtom,
        Erdos249257.shiftedRadixAtom, Erdos249257.shiftedMersenneAtom, hd]
  have heq0 := heq 0
  rw [Erdos249257.tsum_shiftedRadixSupportAtom_zero] at heq0
  simpa only [displacement, heq N, heq0] using hsumle
end
