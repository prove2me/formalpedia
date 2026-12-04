-- Prove2me | Theorems.hex_e8.hex_ca.Thm_actualSurvivingLadderMarginalsAndLaplaceOnAnySpaceV1
-- name    : actualSurvivingLadderMarginalsAndLaplaceOnAnySpaceV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T16:56:04.079437+00:00
-- url     : https://prove2.me/theorems/e8ca584c-65c7-5ba8-8884-1257dfb00fb5
-- title:
--   Actual surviving ladder-height kernels on any sample space
-- statement:
--   Construct the scalar ladder-height survival kernel by projecting the completed joint ladder kernel. Identify its tests and original-space Laplace transform by the invariance of nonnegative integrals under measure completion.
-- source:
--   Kyprianou Chapter 7 Theorem 7.6

import Theorems.hex_fa.hex_ad.Thm_actualBivariateLadderKernelMeasurableV1
import Theorems.hex_fc.hex_d4.Thm_arbitraryLIntegralPreservedByCompletionV1
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Mathlib
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory Set ProbabilityTheory Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

open scoped Topology

theorem actualSurvivingLadderMarginalsAndLaplaceOnAnySpaceV1
    {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (F : NNReal → MeasurableSpace Ω) (L : NNReal → Ω → NNReal)
    (hX : IsRealLevyProcess P X) (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (κ : ℝ → ℝ) (a : ℝ)
    (hLap : ∀ θ : ℝ, a ≤ θ → ∀ r : NNReal,
      (∫ w, let tau := inverseLocalTime L r w
        if tau = ⊤ then (0 : ℝ) else Real.exp (-θ*runningMaximum X (tau.untopD 0) w) ∂P) =
        Real.exp (-(r:ℝ)*κ θ)) :
    ∃ K : ℝ → Measure ℝ, Measurable K ∧
      (∀ r B, MeasurableSet B →
        K r B = P {w | let tau := inverseLocalTime L r.toNNReal w
          tau ≠ ⊤ ∧ runningMaximum X (tau.untopD 0) w ∈ B}) ∧
      (∀ r, K r (Iio 0) = 0) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ θ : ℝ, a ≤ θ →
        (∫⁻ y, ENNReal.ofReal (Real.exp (-θ*y)) ∂K t) =
          ENNReal.ofReal (Real.exp (-t*κ θ))) := by sorry
