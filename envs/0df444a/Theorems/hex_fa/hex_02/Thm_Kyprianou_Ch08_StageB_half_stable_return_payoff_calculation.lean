-- Prove2me | Theorems.hex_fa.hex_02.Thm_Kyprianou_Ch08_StageB_half_stable_return_payoff_calculation
-- name    : Kyprianou.Ch08.StageB.half_stable_return_payoff_calculation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:17:46.050887+00:00
-- url     : https://prove2.me/theorems/fa021479-1b76-5879-91b1-72703f55bfae
-- title:
--   Half-stable positive-time return from actual ruin geometry
-- statement:
--   For the bounded-variation half-stable difference model, given the exact post-ruin geometry of positive zero visits, the zero-visit probability is one half.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Theorems.hex_87.hex_22.Thm_Kyprianou_Ch08_StageB_bvZeroReserveAllTimeRuinPayoff
import Theorems.hex_86.hex_57.Thm_Kyprianou_Ch08_StageB_fixed_largest_root_strict_upcrossing_probability
import Theorems.hex_a2.hex_da.Thm_Kyprianou_Ch08_StageB_half_stable_tilted_first_jump_moment
import Theorems.hex_76.hex_4a.Thm_Kyprianou_Ch08_StageB_strictRuinClockMeasurableAndPredictableSurvival
import Theorems.hex_b7.hex_95.Thm_Kyprianou_Ch08_StageB_bvZeroReturnProbabilityFromStoppedDeficitRestart
import Theorems.hex_91.hex_dd.Thm_AvramDividend_Classical_avram_bv_residual9_isLevyProcess_of_ae_time_sections

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
open AvramDividend.Classical Kyprianou.Ch08 Kyprianou.Ch08.StageB

/-- Conditional on the strict-ruin return geometry, the actual half-stable
source's positive zero-visit probability is one half. The expectation is the
actual killed-reserve payoff, not the return of an auxiliary process. -/

theorem Kyprianou.Ch08.StageB.half_stable_return_payoff_calculation {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    (A : SpectrallyNegativeLevy P F) [SFinite A.ν]
    (D : SpectrallyNegativeModel Ω P) (hBV : A.BoundedVariation)
    (hDBV : HasBoundedVariationTriplet D.gaussianCoefficient D.triplet.levyMeasure)
    (hAe : ∀ᵐ w ∂P, ∀ t, A.X t w = D.X t w)
    (hν : A.ν = D.triplet.levyMeasure)
    (hJ : Measurable (fun p : ℝ≥0 × Ω => A.X p.1 p.2))
    (hL : Measurable[F.rightCont.predictable] (fun p : ℝ≥0 × Ω => Function.leftLim (fun u => A.X u p.2) p.1))
    (ψ : ℝ → ℝ) (W : ℝ → ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (hW : HasSourceScaleFamily ψ W)
    (hE : ∀ β : ℝ, 0 ≤ β → A.ψ β = β - Real.sqrt (2 * β))
    (hPhi : Phi ψ 0 = 2) (hd : A.drift = 1)
    (hdD : bvDrift (-D.triplet.drift) D.triplet.levyMeasure = 1) :
    let τ := tauMinus A.X 0
    let r := fun w => (τ w).untopD 0
    (∀ᵐ w ∂(P.restrict {w | τ w ≠ ⊤}), A.X (r w) w < 0) →
    (∀ᵐ w ∂P, (∃ t : ℝ≥0, 0 < t ∧ A.X t w = 0) ↔
      (τ w ≠ ⊤ ∧ ∃ u : ℝ≥0, 0 < u ∧ 0 < A.X (r w + u) w)) →
      (P {w | hitNegative D.X 0 w ≠ ⊤}).toReal = 1 / 2 := by sorry
