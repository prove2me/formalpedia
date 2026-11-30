-- Prove2me | solution 1 for ErdosProblems.Erdos257.PaperCompleteR8.dyadic_finite_logarithmic_growth
-- status  : ACCEPTED   (prove)
-- author  : @willcook
-- created : 2026-09-25T01:09:52.444306+00:00
-- url     : https://prove2.me/submissions/a5be82ac-28a8-40d6-b9ac-9cc5a10ec17f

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
import Definitions.hex_16.hex_3e.Def_ErdosProblems_Erdos257_CoverIndependentPeriodicMean
import Definitions.hex_69.hex_00.Def_ErdosProblems_Erdos257_PaperCompleteR7_Displacement
import Definitions.hex_c9.hex_90.Def_ErdosProblems_Erdos257_PaperCompleteR7_AnalyticTargets
import Definitions.hex_b4.hex_6f.Def_ErdosProblems_Erdos257_PaperCompleteR7_CoverKernel
import Definitions.hex_14.hex_16.Def_ErdosProblems_Erdos257_PaperCompleteR8_FiniteMeans
import Definitions.hex_3a.hex_18.Def_ErdosProblems_Erdos257_PaperCompleteR8_CoverPotentialBounds
import Definitions.hex_d5.hex_4a.Def_ErdosProblems_Erdos257_PaperCompleteR8_OptimizedCoverBudget
import Definitions.hex_ca.hex_1f.Def_ErdosProblems_Erdos257_PaperCompleteR8_DyadicDivisorFrames
import Definitions.hex_90.hex_dd.Def_ErdosProblems_Erdos257_PaperCompleteR8_DivisorCubeIncidence
import Definitions.hex_5d.hex_a9.Def_ErdosProblems_Erdos257_PaperCompleteR8_PrimeHarmonicBlocks
import Definitions.hex_07.hex_13.Def_ErdosProblems_Erdos257_PaperCompleteR8_DivisorFrameWeightedBudget
import Definitions.hex_b5.hex_71.Def_ErdosProblems_Erdos257_PaperCompleteR8_MixedGaugeConsumer
import Definitions.hex_ce.hex_44.Def_ErdosProblems_Erdos257_PaperCompleteR8_WeightedPrimeProfile
import Definitions.hex_7c.hex_4d.Def_ErdosProblems_Erdos257_PaperCompleteR8_WeightedFiniteEstimates
import Definitions.hex_9e.hex_08.Def_ErdosProblems_Erdos257_PaperCompleteR8_WeightedFiniteMean
import Definitions.hex_28.hex_4a.Def_ErdosProblems_Erdos257_PaperCompleteR8_WeightedSchedule
import Theorems.hex_bc.hex_5f.Thm_ErdosProblems_Erdos257_PaperCompleteR8_dyadicBlockCount_cast
import Theorems.hex_4a.hex_cc.Thm_ErdosProblems_Erdos257_PaperCompleteR8_dyadic_union_log_pointwise
import Theorems.hex_6e.hex_c7.Thm_ErdosProblems_Erdos257_PaperCompleteR8_exists_dyadic_event_period
import Theorems.hex_c2.hex_b3.Thm_ErdosProblems_Erdos257_PaperCompleteR8_mean_prime_block_dyadic_events
import Mathlib
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Order.Antidiag.Prod
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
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
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.NumberTheory.TsumDivisorsAntidiagonal
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic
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

   
                                                                         

                                                                 
                                                                      
                                                                        
                                                                             
  
noncomputable section

namespace ErdosProblems.Erdos257.PaperCompleteR8
open Finset
open Erdos257PeriodNoncollapse
open ErdosProblems.Erdos257.PaperCompleteR7



/-- Exact mean of all block counts, before imposing the harmonic scale. -/
theorem mean_dyadicBlockCounts (P : ℕ → Finset ℕ) (J : Finset ℕ) (X : ℕ)
    (hP : ∀ k p, p ∈ P k → 0 < p) (hX : 0 < X)
    (hperiod : ∀ k ∈ J, ∀ p ∈ P k, 2 * (2 ^ (k + 2) * p) ∣ X) :
    (∑ n ∈ Icc 1 X, ∑ k ∈ J, (dyadicBlockCount (P k) (k + 2) n : ℝ)) / X =
      ∑ k ∈ J, (∑ p ∈ P k, (1 : ℝ) / p) / (2 * (2 : ℝ) ^ (k + 2)) := by
  classical
  rw [Finset.sum_comm, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k hk
  simp_rw [dyadicBlockCount_cast]
  exact mean_prime_block_dyadic_events (P k) (k + 2) X (hP k) hX (hperiod k hk)

/-- Each prescribed row contributes at least one eighth to the event mean. -/
theorem harmonic_row_event_lower (P : Finset ℕ) (k : ℕ)
    (hS : (2 : ℝ) ^ k ≤ ∑ p ∈ P, (1 : ℝ) / p) :
    (1 / 8 : ℝ) ≤ (∑ p ∈ P, (1 : ℝ) / p) / (2 * (2 : ℝ) ^ (k + 2)) := by
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * 2 ^ (k + 2))).2
  rw [pow_add]
  convert hS using 1 <;> ring
end ErdosProblems.Erdos257.PaperCompleteR8

open Finset
open Erdos257PeriodNoncollapse
open ErdosProblems.Erdos257.PaperCompleteR7
open ErdosProblems in
open ErdosProblems.Erdos257 in
open ErdosProblems.Erdos257.PaperCompleteR8 in
theorem solution (P : ℕ → Finset ℕ) (m : ℕ)
    (hP : ∀ k p, p ∈ P k → Nat.Prime p ∧ 2 < p)
    (hS : ∀ k, (2 : ℝ) ^ k ≤ ∑ p ∈ P k, (1 : ℝ) / p) :
    ∃ X : ℕ, 0 < X ∧
      Real.exp 1 * Real.log 2 * (m : ℝ) / 8 ≤
        finiteLogarithmicMean
          ((Finset.range m).biUnion (fun k => dyadicDivisorFrame ((P k).prod id) k)) X := by
  classical
  let J := Finset.range m
  let F := J.biUnion (fun k => dyadicDivisorFrame ((P k).prod id) k)
  obtain ⟨X, hX, hperiod⟩ := exists_dyadic_event_period P J
    (fun k p hp => (hP k p hp).1.pos)
  refine ⟨X, hX, ?_⟩
  have havg := mean_dyadicBlockCounts P J X
    (fun k p hp => (hP k p hp).1.pos) hX hperiod
  have hrows : (m : ℝ) / 8 ≤
      ∑ k ∈ J, (∑ p ∈ P k, (1 : ℝ) / p) / (2 * (2 : ℝ) ^ (k + 2)) := by
    have h := Finset.sum_le_sum (s := J) (fun k _ => harmonic_row_event_lower (P k) k (hS k))
    simpa only [Finset.sum_const, nsmul_eq_mul, J, Finset.card_range, div_eq_mul_inv, one_mul] using h
  have hc : 0 ≤ Real.exp 1 * Real.log 2 := mul_nonneg (Real.exp_pos 1).le
    (Real.log_nonneg (by norm_num))
  have hpoint : ∀ n ∈ Icc 1 X,
      Real.exp 1 * Real.log 2 * (∑ k ∈ J, (dyadicBlockCount (P k) (k + 2) n : ℝ)) ≤
        Real.exp 1 * Real.log ((F.filter (fun a => a ∣ n)).card : ℝ) := by
    intro n hn
    have hp := dyadic_union_log_pointwise P J n (by
      have := (Finset.mem_Icc.mp hn).1
      omega) hP
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hp (Real.exp_pos 1).le
  have hmean : Real.exp 1 * Real.log 2 *
      ((∑ n ∈ Icc 1 X, ∑ k ∈ J, (dyadicBlockCount (P k) (k + 2) n : ℝ)) / X) ≤
        finiteLogarithmicMean F X := by
    rw [← mul_div_assoc, Finset.mul_sum]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum hpoint) (Nat.cast_nonneg X)
  rw [havg] at hmean
  have hscaled := mul_le_mul_of_nonneg_left hrows hc
  have htotal := hscaled.trans hmean
  simpa only [mul_div_assoc] using htotal
end
