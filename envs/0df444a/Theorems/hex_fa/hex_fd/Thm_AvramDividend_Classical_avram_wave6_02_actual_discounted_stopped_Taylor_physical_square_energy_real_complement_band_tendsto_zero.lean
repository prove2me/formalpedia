-- Prove2me | Theorems.hex_fa.hex_fd.Thm_AvramDividend_Classical_avram_wave6_02_actual_discounted_stopped_Taylor_physical_square_energy_real_complement_band_tendsto_zero
-- name    : AvramDividend.Classical.avram_wave6_02_actual_discounted_stopped_Taylor_physical_square_energy_real_complement_band_tendsto_zero
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-02T08:15:56.919793+00:00
-- url     : https://prove2.me/theorems/fafd6a14-699b-4ef6-9d5f-9454b02ed739
-- title:
--   Actual original predictable square-energy finite-band complement real integrals tend to zero
-- statement:
--   For the actual original-filtration discounted inclusive ruin-stopped controlled Taylor GW and any increasing exhaustive measurable source marked bands, the real physical product square-energy integral over excluded marks converges to zero. The integrable GW² controls the tail without any raw small-jump first moment.
-- source:
--   Original physical source square-integrability theorem, actual measurable predictably stopped energy, pinned Bochner dominated convergence.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_1a.hex_14.Thm_AvramDividend_Classical_avram_wave6_02_actual_discounted_ruin_stopped_Taylor_rightcont_product_MemLp
import Theorems.hex_84.hex_54.Thm_AvramDividend_Classical_avram_wave6_02_actual_discounted_stopped_Taylor_rightcont_physical_product_L1_energy
import Theorems.hex_18.hex_c4.Thm_AvramDividend_Classical_avram_wave6_02_actual_discounted_ruin_stopped_Taylor_predictable_square_integrable
open MeasureTheory Set Filter Topology AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section

theorem AvramDividend.Classical.avram_wave6_02_actual_discounted_stopped_Taylor_physical_square_energy_real_complement_band_tendsto_zero
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (x : ℝ) (D : ℝ≥0 → Ω → ℝ)
    (hD : IsDividendStrategy 𝓕 D)
    (w : ℝ → ℝ) (C u v δ : ℝ)
    (hw : ContDiffOn ℝ 2 w (Ioo 0 C))
    (hw_cont : ContinuousOn w (Ici 0))
    (hw_neg : ∀ y : ℝ, y < 0 → w y = 0)
    (hu : 0 < u) (hδ : 0 < δ) (hδone : δ ≤ 1)
    (huv : u + δ < v) (hv : v < C)
    (q : ℝ) (hq : 0 ≤ q) (T : ℝ≥0)
    (μ : @Measure (ℝ≥0 × Ω) (𝓕.rightCont.predictable))
    (hμ : μ Set.univ < ⊤) :
    let a : (ℝ≥0 × Ω) → ℝ := fun p =>
      if p.1 ≤ T then Real.exp (-(q * (p.1 : ℝ))) else 0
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
    let GW : ((ℝ≥0 × Ω) × ℝ) → ℝ := fun p => a p.1 * HS p
    (letI : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.rightCont.predictable;
      ∀ (B : ℕ → Set (((ℝ≥0 × Ω) × ℝ)))
        (hB : ∀ n, MeasurableSet (B n))
        (hBmono : Monotone B)
        (hBcover : (⋃ n, B n) = Set.univ),
      Tendsto (fun n =>
        ∫ p, ((B n)ᶜ).indicator (fun p => GW p ^ 2) p
          ∂(μ.prod (X.ν.restrict (Iio (0 : ℝ)))))
        atTop (𝓝 (0 : ℝ))) := by sorry
