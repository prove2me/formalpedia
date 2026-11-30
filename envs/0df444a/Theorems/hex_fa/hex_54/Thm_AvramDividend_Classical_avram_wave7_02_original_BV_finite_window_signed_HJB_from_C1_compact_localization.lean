-- Prove2me | Theorems.hex_fa.hex_54.Thm_AvramDividend_Classical_avram_wave7_02_original_BV_finite_window_signed_HJB_from_C1_compact_localization
-- name    : AvramDividend.Classical.avram_wave7_02_original_BV_finite_window_signed_HJB_from_C1_compact_localization
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-02T21:21:14.256625+00:00
-- url     : https://prove2.me/theorems/fa54021f-fa40-4f5e-afd7-239c085ddbbc
-- title:
--   Original BV finite-window signed predictable generator and Stieltjes HJB budget directly from C1 compact localisation
-- statement:
--   On the genuine original BV Lévy process and capped dividend strategy, the local signed generator/Stieltjes HJB upper budget requires neither a separate dividend jump inequality, an exogenous derivative bound nor an independent nonnegative clock assumption. The automatic cap openness plus compact C1 derivative continuity supplies K, and physical paymentTimes membership supplies 0≤t. These feed into the already Proved source finite-window signed HJB theorem. Explicit genuine generator and dividend integrability and predictable localization conditions remain, as does the necessary stopped martingale expectation and terminal passage.
-- source:
--   Compose Proved original cap openness bcf24f3a, paymentTimes membership 71123237, pinned Mathlib compact derivative boundedness, and Proved physical signed generator/Stieltjes local budget a48ad87e.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_bc.hex_f2.Thm_AvramDividend_Classical_avram_wave6_chat09_ENNReal_positive_cap_interior_isOpen
import Theorems.hex_71.hex_12.Thm_AvramDividend_Classical_paymentTimes_membership_to_nNReal_active
import Theorems.hex_a4.hex_8a.Thm_AvramDividend_Classical_avram_wave7_02_original_BV_finite_window_signed_generator_stieltjes_HJB_with_bounded_gradient
open MeasureTheory Set
open scoped NNReal ENNReal
open AvramDividend.Classical
noncomputable section

theorem AvramDividend.Classical.avram_wave7_02_original_BV_finite_window_signed_HJB_from_C1_compact_localization
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : X.BoundedVariation)
    (q : ℝ) (hq : 0 ≤ q) (w : ℝ → ℝ) (C : ℝ≥0∞) (hC : 0 < C)
    (hw_cont : ContinuousOn w (Ici 0)) (hw0 : 0 ≤ w 0)
    (hw_smooth : ContDiffOn ℝ 1 w
      {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (hw_gen : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C →
      X.GeneratorIntegrable w y ∧ X.generator w y - q * w y ≤ 0)
    (hw_grad : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C → 1 ≤ deriv w y)
    (x : ℝ) (hx : 0 ≤ x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (ω : Ω) (μ : @Measure (ℝ≥0 × Ω) (𝓕.rightCont.predictable))
    (E : Set (ℝ≥0 × Ω))
    (hEm : MeasurableSet[𝓕.rightCont.predictable] E)
    (hEregion : ∀ p ∈ E,
      0 < Function.leftLim (fun s : ℝ≥0 =>
        x + X.X s p.2 - rightLimit D s p.2) p.1 ∧
      ENNReal.ofReal (Function.leftLim (fun s : ℝ≥0 =>
        x + X.X s p.2 - rightLimit D s p.2) p.1) < C)
    (F : (ℝ≥0 × Ω) → ℝ)
    (hF : ∀ p ∈ E, F p =
      Real.exp (-(q * (p.1 : ℝ))) *
      (X.generator w (Function.leftLim (fun s : ℝ≥0 =>
        x + X.X s p.2 - rightLimit D s p.2) p.1) -
      q * w (Function.leftLim (fun s : ℝ≥0 =>
        x + X.X s p.2 - rightLimit D s p.2) p.1)))
    (hFI : IntegrableOn F E μ)
    (A : Set ℝ) (hAm : MeasurableSet A)
    (hAregion : ∀ t ∈ A,
      0 < riskProcess X x D t.toNNReal ω ∧
      ENNReal.ofReal (riskProcess X x D t.toNNReal ω) < C)
    (T : ℝ≥0)
    (hAwindow : A ⊆ paymentTimes (ruinTime X x D ω) ∩ Iic (T : ℝ))
    (a b : ℝ) (hab : a ≤ b)
    (hBand : Icc a b ⊆
      {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (hReserveBand : ∀ t ∈ A,
      riskProcess X x D t.toNNReal ω ∈ Icc a b)
    (hMeas : AEStronglyMeasurable
      (fun t : ℝ => Real.exp (-(q * t)) *
        (1 - deriv w (riskProcess X x D t.toNNReal ω)))
      ((dividendMeasure D ω).restrict A)) :
    (w (x - rightLimit D 0 ω) + rightLimit D 0 ω) +
      (∫ p in E, F p ∂μ) +
      (∫ t in A, Real.exp (-(q * t)) *
        (1 - deriv w (riskProcess X x D t.toNNReal ω))
        ∂(dividendMeasure D ω)) ≤ w x := by sorry
