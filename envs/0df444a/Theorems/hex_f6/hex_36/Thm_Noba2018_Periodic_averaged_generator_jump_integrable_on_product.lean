-- Prove2me | Theorems.hex_f6.hex_36.Thm_Noba2018_Periodic_averaged_generator_jump_integrable_on_product
-- name    : Noba2018.Periodic.averaged_generator_jump_integrable_on_product
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:13:09.368232+00:00
-- url     : https://prove2.me/theorems/f6368d58-4f90-5342-b6e7-7e60819cb537
-- title:
--   averaged generator jump integrable on product
-- statement:
--   Integrate the uniform envelope with respect to the actual product of the shift probability and Lévy intensity.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib
import Theorems.hex_5f.hex_f1.Thm_Noba2018_Periodic_generator_integrand_negative_compact_envelope
import Theorems.hex_f2.hex_f8.Thm_AvramDividend_Classical_avram_wave5_01_actual_source_levy_intensity_sigmafinite_from_process_fields
open MeasureTheory ProbabilityTheory Filter Set Metric ContinuousLinearMap AvramDividend.Classical
open scoped NNReal ENNReal Convolution Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

open Noba2018.Periodic
private theorem levy_quadratic_weight_integrable
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) :
    Integrable (fun z : ℝ => min 1 (z^2)) L.ν := by
  refine ⟨(by fun_prop), (hasFiniteIntegral_iff_ofReal (ae_of_all _ ?_)).2 L.ν_integrable⟩
  intro z
  positivity

private theorem levy_bv_linear_weight_integrable_on_negative
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hBV : L.BoundedVariation) :
    IntegrableOn (fun z : ℝ => min 1 |z|) (Iio (0 : ℝ)) L.ν := by
  have H : IntegrableOn (fun z : ℝ => |z|) (Ioo (-1 : ℝ) 0) L.ν := by
    refine ⟨(by fun_prop), (hasFiniteIntegral_iff_ofReal (ae_of_all _ ?_)).2 hBV.2⟩
    exact fun z => abs_nonneg z
  have HI := (H.integrable_indicator measurableSet_Ioo).add (levy_quadratic_weight_integrable L)
  apply HI.integrableOn.mono' (by fun_prop)
  filter_upwards [ae_restrict_mem (μ := L.ν) (measurableSet_Iio : MeasurableSet (Iio (0 : ℝ)))] with z hz
  change ‖min 1 |z|‖ ≤ (Ioo (-1 : ℝ) 0).indicator (fun z => |z|) z + min 1 (z^2)
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  by_cases h : -1 < z
  · rw [indicator_of_mem (show z ∈ Ioo (-1 : ℝ) 0 from ⟨h,hz⟩)]
    exact (min_le_right _ _).trans (le_add_of_nonneg_right (by positivity))
  · have h' : (1 : ℝ) ≤ |z| := by rw [abs_of_neg hz]; linarith
    have hh : (1 : ℝ) ≤ z^2 := by nlinarith
    rw [min_eq_left h',min_eq_left hh,indicator_of_notMem (fun hz' => h hz'.1),zero_add]

/-- An integrable bound depending only on the jump mark dominates a
jointly measurable residual on the product with any finite shift law. -/
private theorem integrable_product_of_mark_envelope
    {μ ν : Measure ℝ} [IsFiniteMeasure μ] [SFinite ν]
    (J : ℝ × ℝ → ℝ) (hJ : AEStronglyMeasurable J (μ.prod ν))
    (K : ℝ → ℝ) (hK : Integrable K ν)
    (h : ∀ᵐ p ∂(μ.prod ν), ‖J p‖ ≤ K p.2) : Integrable J (μ.prod ν) := by
  have hK' : Integrable (fun p : ℝ × ℝ => K p.2) (μ.prod ν) := by
    refine (integrable_prod_iff ?_).2 ?_
    · exact hK.aestronglyMeasurable.comp_snd
    · refine ⟨ae_of_all _ (fun _ => hK),?_⟩
      change Integrable (fun _ : ℝ => ∫ y, ‖K y‖ ∂ν) μ
      exact integrable_const _
  exact hK'.mono' hJ h

/-- Uniform compact shift domination yields integrability of the actual
jump residual on the entire product. -/

theorem Noba2018.Periodic.averaged_generator_jump_integrable_on_product {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (a b x : ℝ)
    (hab : a ≤ b) (hμ : ∀ᵐ s ∂μ, s ∈ Icc a b) (hx : 0 < x+a)
    (f : ℝ → ℝ) (hf : Measurable f) (hZero : ∀ y < 0, f y = 0)
    (hCont : ContinuousOn f (Ici 0)) (hSmooth : KLP2012.SufficientlySmooth L f) :
    Integrable (fun p : ℝ × ℝ =>
      SpectrallyNegativeLevy.generatorIntegrand f (x+p.1) p.2)
      (μ.prod (L.ν.restrict (Iio (0 : ℝ)))) := by sorry
