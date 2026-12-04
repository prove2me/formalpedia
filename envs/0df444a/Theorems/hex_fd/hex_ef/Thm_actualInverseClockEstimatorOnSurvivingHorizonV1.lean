-- Prove2me | Theorems.hex_fd.hex_ef.Thm_actualInverseClockEstimatorOnSurvivingHorizonV1
-- name    : actualInverseClockEstimatorOnSurvivingHorizonV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T14:50:42.523833+00:00
-- url     : https://prove2.me/theorems/fdef701e-b251-5c33-b125-e51e69b91ca5
-- title:
--   Actual inverse-clock range estimator on survival
-- statement:
--   At a surviving fixed ladder level, the estimator built from the full closed inverse range is almost surely measurable and its squared error is bounded by the centered surviving Laplace rate.
-- source:
--   Kyprianou (2006), Chapter 7, Theorem 7.7

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.NNReal.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Neighborhoods
import Theorems.hex_f1.hex_f7.Thm_Kyprianou_Ch06_WorkerC_conditionedKilledIncrementRegeneration
import Theorems.hex_36.hex_3e.Thm_Kyprianou_Ch06_WorkerC_boundedLadderPathCadlag
import Theorems.hex_26.hex_04.Thm_Kyprianou_Ch06_WorkerC_inverseClockSurvivalAndMonotonicity
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open Set Filter MeasureTheory ProbabilityTheory Kyprianou.Ch06
open scoped Topology NNReal Interval ENNReal BigOperators
set_option autoImplicit false

theorem actualInverseClockEstimatorOnSurvivingHorizonV1
    {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal) (hX : IsRealLevyProcess P X)
    (G : NNReal → MeasurableSpace Ω) (Z : NNReal → Ω → NNReal × NNReal)
    (R : NNReal → Set Ω)
    (hG : Monotone G) (hGm : ∀ t, G t ≤ m)
    (hZ : ∀ t, @Measurable Ω (NNReal × NNReal) (G t) inferInstance (Z t))
    (hR : ∀ t, @MeasurableSet Ω (G t) (R t))
    (hAnti : Antitone R) (hPos : ∀ t, P (R t) ≠ 0)
    (hAE : ∀ᵐ w ∂P, ∀ t, Z t w = ((inverseLocalTime L t w).untopD 0,0) ∧
      (w ∈ R t ↔ inverseLocalTime L t w ≠ ⊤))
    (hZ0 : ∀ᵐ w ∂P, Z 0 w = (0,0))
    (hReg : ∀ s t, ∀ D : Set Ω, @MeasurableSet Ω (G s) D →
      ∀ B : Set (NNReal × NNReal), MeasurableSet B →
        P (D ∩ R (s+t) ∩ {w | Z (s+t) w - Z s w ∈ B}) =
          P (D ∩ R s) * P (R t ∩ Z t ⁻¹' B))
    (φ : ℝ → ℝ)
    (hφ : ∀ q : ℝ, 0 ≤ q → ∀ t : NNReal,
      (∫ w in R t, Real.exp (-q * ((Z t w).1:ℝ)) ∂P) = Real.exp (-(t:ℝ) * φ q))
    (H : NNReal) (hH : 0 < H) (q : ℝ) (hq : 0 ≤ q) :
    let Q := (P (R H))⁻¹ • P.restrict (R H)
    let S (w : Ω) : Set ℝ := {r | ∃ (t u : NNReal), r = (u:ℝ) ∧
      inverseLocalTime L t w = (u : WithTop NNReal)}
    let A (w : Ω) := ∫ x in 0..(↑((inverseLocalTime L H w).untopD 0 : NNReal):ℝ),
      q * Real.exp (-q*(x-sSup (closure (S w) ∩ Iio x)))
    let C := (H:ℝ)*(φ q-φ 0)
    AEMeasurable A Q ∧ (∫⁻ w, ENNReal.ofReal ((A w-C)^2) ∂Q) ≤ ENNReal.ofReal C := by sorry
