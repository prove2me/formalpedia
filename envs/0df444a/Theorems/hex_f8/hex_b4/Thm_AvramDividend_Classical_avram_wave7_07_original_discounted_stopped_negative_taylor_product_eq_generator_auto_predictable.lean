-- Prove2me | Theorems.hex_f8.hex_b4.Thm_AvramDividend_Classical_avram_wave7_07_original_discounted_stopped_negative_taylor_product_eq_generator_auto_predictable
-- name    : AvramDividend.Classical.avram_wave7_07_original_discounted_stopped_negative_taylor_product_eq_generator_auto_predictable
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-02T20:47:36.779206+00:00
-- url     : https://prove2.me/theorems/f8b410a3-5f18-4c83-be7d-ede48f079c8a
-- title:
--   Original stopped Lévy negative-jump discounted C² generator identity with automatic time-predictability
-- statement:
--   The original stopped negative Lévy jump Taylor Bochner product integral under exp(-q t) equals the original source generator negative mark drift for q≥0 on any finite original predictable clock, without separately assuming the deterministic discount's predictability. Derive using the proved predictable time-cylinder generation result and the exact source discounted compensation theorem.
-- source:
--   W7-07 end-user W7-08 source discounted compensation with no hdisc hypothesis

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_42.hex_b5.Thm_AvramDividend_Classical_avram_wave7_07_original_discounted_stopped_negative_taylor_product_eq_generator
import Theorems.hex_6a.hex_b9.Thm_AvramDividend_Classical_avram_wave7_07_original_predictable_time_exponential_discount_measurable

open MeasureTheory Filter Set Topology AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section

theorem AvramDividend.Classical.avram_wave7_07_original_discounted_stopped_negative_taylor_product_eq_generator_auto_predictable
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (x : ℝ) (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (w : ℝ → ℝ) (C u v δ : ℝ)
    (hw : ContDiffOn ℝ 2 w (Ioo 0 C))
    (hw_cont : ContinuousOn w (Ici 0))
    (hw_neg : ∀ y : ℝ, y < 0 → w y = 0)
    (hu : 0 < u) (hδ : 0 < δ) (hδone : δ ≤ 1)
    (huv : u + δ < v) (hv : v < C)
    (μ : @Measure (ℝ≥0 × Ω) (𝓕.rightCont.predictable))
    (hμ : μ Set.univ < ⊤)
    (q : ℝ) (hq : 0 ≤ q) :
    let Y : ℝ≥0 × Ω → ℝ := fun p => Function.leftLim
      (fun s : ℝ≥0 => x + X.X s p.2 - rightLimit D s p.2) p.1
    let H : ((ℝ≥0 × Ω) × ℝ) → ℝ := fun p =>
      (if Y p.1 ∈ Icc (u + δ) v then
        w (Y p.1 + p.2) - w (Y p.1) else 0) -
      (if -1 < p.2 then
        p.2 * (if Y p.1 ∈ Icc (u + δ) v then deriv w (Y p.1) else 0)
        else 0)
    let HS : ((ℝ≥0 × Ω) × ℝ) → ℝ := fun p =>
      (if (p.1.1 : ℝ≥0∞) ≤ ruinTime X x D p.1.2 then (1 : ℝ) else 0) * H p
    let G : ((ℝ≥0 × Ω) × ℝ) → ℝ := fun p =>
      (if (p.1.1 : ℝ≥0∞) ≤ ruinTime X x D p.1.2 then (1 : ℝ) else 0) *
      (if Y p.1 ∈ Icc (u + δ) v then
        SpectrallyNegativeLevy.generatorIntegrand w (Y p.1) p.2 else 0)
    (∫ r : ((ℝ≥0 × Ω) × ℝ),
      Real.exp (-(q * (r.1.1 : ℝ))) * HS r
      ∂(letI : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.rightCont.predictable
        μ.prod (X.ν.restrict (Iio (0 : ℝ))))) =
    (∫ p : ℝ≥0 × Ω,
      Real.exp (-(q * (p.1 : ℝ))) *
        (∫ z in Iio (0 : ℝ), G (p,z) ∂X.ν) ∂μ) := by sorry
