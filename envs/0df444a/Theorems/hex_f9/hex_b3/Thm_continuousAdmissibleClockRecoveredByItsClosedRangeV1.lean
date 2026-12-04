-- Prove2me | Theorems.hex_f9.hex_b3.Thm_continuousAdmissibleClockRecoveredByItsClosedRangeV1
-- name    : continuousAdmissibleClockRecoveredByItsClosedRangeV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T14:53:59.838761+00:00
-- url     : https://prove2.me/theorems/f9b3733b-3aae-5726-a498-eaae701218cb
-- title:
--   Recovery of the actual regular local time from its closed range
-- statement:
--   A continuous zero-start admissible maximum clock is recovered before its terminal plateau, almost surely simultaneously at all chronological times, from the closed range of its finite inverse. The common estimator is the exponentially discounted integral of the distance from the last strictly earlier range point, divided by the scalar inverse rate less its killing rate.
-- source:
--   Kyprianou (2006), Chapter 7, Theorem 7.7

import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.NNReal.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Neighborhoods
import Mathlib.Topology.Order.LeftRightLim
import Theorems.hex_36.hex_3e.Thm_Kyprianou_Ch06_WorkerC_boundedLadderPathCadlag
import Theorems.hex_f1.hex_f7.Thm_Kyprianou_Ch06_WorkerC_conditionedKilledIncrementRegeneration
import Theorems.hex_c5.hex_7f.Thm_Kyprianou_Ch06_WorkerC_continuousInverseRestart
import Theorems.hex_3d.hex_c7.Thm_Kyprianou_Ch06_WorkerC_continuousInverseSequenceRegenerationWithoutCompleteness
import Theorems.hex_26.hex_04.Thm_Kyprianou_Ch06_WorkerC_inverseClockSurvivalAndMonotonicity
import Theorems.hex_8b.hex_8b.Thm_bivariateLaplaceSubprobabilitySemigroupExponentV1
import Theorems.hex_8b.hex_e0.Thm_killedRegenerativeKernelConvolutionV1
import Theorems.hex_da.hex_cb.Thm_survivingBivariateLawKernelAnalyticInputsV1
open Set Filter MeasureTheory ProbabilityTheory Kyprianou.Ch06
open scoped Topology NNReal Interval ENNReal BigOperators
set_option autoImplicit false

theorem continuousAdmissibleClockRecoveredByItsClosedRangeV1
    {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Ω) (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal)
    (hX : IsRealLevyProcess P X) (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hCont : ∀ᵐ w ∂P, Continuous (fun t => L t w) ∧ L 0 w = 0) :
    let S (w : Ω) : Set ℝ := {r | ∃ (t u : NNReal), r = (u:ℝ) ∧
      inverseLocalTime L t w = (u : WithTop NNReal)}
    let A (q : ℝ) (w : Ω) (t : NNReal) := ∫ x in 0..(t:ℝ),
      q * Real.exp (-q*(x-sSup (closure (S w) ∩ Iio x)))
    ∃ φ : ℝ → ℝ, Tendsto φ atTop atTop ∧
      (∀ᵐ w ∂P, inverseLocalTime L 0 w = (↑(0:NNReal) : WithTop NNReal)) ∧
      ∀ q : ℕ → ℝ, (∀ n, 0 ≤ q n) → (∀ n, (2:ℝ)^n ≤ φ (q n)-φ 0) →
      ∀ᵐ w ∂P, ∀ t : NNReal, (∃ u, L t w < L u w) →
        Tendsto (fun n => A (q n) w t / (φ (q n)-φ 0)) atTop (𝓝 (L t w:ℝ)) := by sorry
