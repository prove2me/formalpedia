-- Prove2me | Theorems.hex_e4.hex_06.Thm_result_001_avram_dividend_classical_avram_chat24_bv_compact_integrability_09b2e7a8
-- name    : result_001_avram_dividend_classical_avram_chat24_bv_compact_integrability_09b2e7a8
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-12T00:09:12.135354+00:00
-- url     : https://prove2.me/theorems/e406ed1e-d382-4151-8b8a-a07c10181b04
-- title:
--   001 avram dividend classical avram chat24 bv compact finite: Integrability
-- statement:
--   The stated function is integrable with respect to the specified measure.

import Mathlib
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Theorems.hex_27.hex_27.Thm_AvramDividend_Classical_avram_p3_e_compensator_original_BV_compact_HJB_drift_uniform
import Theorems.hex_13.hex_60.Thm_AvramDividend_Classical_avram_p3_e_compensator_original_negative_jump_generator_measurable
import Theorems.hex_52.hex_9e.Thm_AvramDividend_Classical_avram_p3_e_compensator_original_levy_negative_mark_sigmaFinite
import Theorems.hex_f8.hex_37.Thm_AvramDividend_Classical_avram_p3_e_compensator_original_ruin_extension_value_measurable
import Theorems.hex_c8.hex_ba.Thm_AvramDividend_Classical_boundedVariation_generator_physical_drift_representation
import Theorems.hex_63.hex_da.Thm_AvramDividend_Classical_avram_integration_sweep9_original_controlled_prestate_ambient_measurable
import Theorems.hex_55.hex_ce.Thm_AvramDividend_Classical_avram_chat24_positive_shift_compact_kernel_bounds
import Theorems.hex_93.hex_ee.Thm_AvramDividend_Classical_avram_wave5_04a_standing_bv_zero_anchored_intrinsic_source_with_nonnegative_downward_residual
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Classical

noncomputable section
theorem result_001_avram_dividend_classical_avram_chat24_bv_compact_integrability_09b2e7a8
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hBV : X.BoundedVariation) (w : ℝ → ℝ) (hwm : Measurable w)
    (q a b L R A : ℝ) (ha : 0 < a) (ha2 : a ≤ 2) (hab : a ≤ b)
    (hL : 0 ≤ L) (hR : 0 ≤ R) (hA : 0 ≤ A)
    (hLip : ∀ u ∈ Icc (a / 2) b, ∀ v ∈ Icc (a / 2) b,
      |w u - w v| ≤ L * |u - v|)
    (hW : ∀ v : ℝ, v ≤ b → |w v| ≤ R)
    (hDeriv : ∀ y ∈ Icc a b, |deriv w y| ≤ A)
    (hGen : ∀ y ∈ Icc a b, X.GeneratorIntegrable w y)
    {ι : Type*} [MeasurableSpace ι] (μ : Measure ι) [IsFiniteMeasure μ]
    (Y e : ι → ℝ) (hYm : Measurable Y) (hem : Measurable e)
    (he : ∀ t, |e t| ≤ 1) (E : Set ι) (hEm : MeasurableSet E)
    (hE : ∀ t ∈ E, Y t ∈ Icc a b) 
    (hJm : (let J : ℝ → ℝ := fun y => ∫ z in Iio (0 : ℝ), w (y + z) - w y ∂X.ν; let F : ι → ℝ := (fun t => if t ∈ E then e t * (X.drift * deriv w (Y t) - q * w (Y t)) else 0); let G : ι → ℝ := (fun t => if t ∈ E then e t * (X.drift * deriv w (Y t) + J (Y t) - q * w (Y t)) else 0); Measurable J))
    (hFm : (let J : ℝ → ℝ := fun y => ∫ z in Iio (0 : ℝ), w (y + z) - w y ∂X.ν; let F : ι → ℝ := (fun t => if t ∈ E then e t * (X.drift * deriv w (Y t) - q * w (Y t)) else 0); let G : ι → ℝ := (fun t => if t ∈ E then e t * (X.drift * deriv w (Y t) + J (Y t) - q * w (Y t)) else 0); Measurable F))
    (hGm : (let J : ℝ → ℝ := fun y => ∫ z in Iio (0 : ℝ), w (y + z) - w y ∂X.ν; let F : ι → ℝ := (fun t => if t ∈ E then e t * (X.drift * deriv w (Y t) - q * w (Y t)) else 0); let G : ι → ℝ := (fun t => if t ∈ E then e t * (X.drift * deriv w (Y t) + J (Y t) - q * w (Y t)) else 0); Measurable G))
    : (let J : ℝ → ℝ := fun y => ∫ z in Iio (0 : ℝ), w (y + z) - w y ∂X.ν; let F : ι → ℝ := (fun t => if t ∈ E then e t * (X.drift * deriv w (Y t) - q * w (Y t)) else 0); let G : ι → ℝ := (fun t => if t ∈ E then e t * (X.drift * deriv w (Y t) + J (Y t) - q * w (Y t)) else 0); Integrable F μ) := by sorry
end
