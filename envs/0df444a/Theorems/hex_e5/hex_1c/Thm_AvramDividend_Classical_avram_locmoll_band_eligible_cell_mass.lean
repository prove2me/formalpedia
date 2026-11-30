-- Prove2me | Theorems.hex_e5.hex_1c.Thm_AvramDividend_Classical_avram_locmoll_band_eligible_cell_mass
-- name    : AvramDividend.Classical.avram_locmoll_band_eligible_cell_mass
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T07:14:56.086688+00:00
-- url     : https://prove2.me/theorems/e51c9df9-bba2-568a-b1b1-75ec53d52fa0
-- title:
--   Exact eligible clipped positive cell mass equals the chronological dividend increment
-- statement:
--   Exact eligible clipped positive cell mass equals the chronological dividend increment
-- source:
--   Exact physical dividend cell certificate 26046577-5352-401a-93c1-5e0820265669

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem AvramDividend.Classical.avram_locmoll_band_eligible_cell_mass
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (x : ℝ)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (ω : Ω) (a b θ : ℝ≥0) (hab : a < b) (hbθ : b ≤ θ)
    (hθ : (θ : ℝ≥0∞) ≤ ruinTime X x D ω) :
    let μ := (dividendMeasure D ω).restrict
      (paymentTimes (ruinTime X x D ω) ∩ Iic (θ : ℝ))
    (μ (Ioc (a : ℝ) (b : ℝ))).toReal =
      (if (b : ℝ≥0∞) < ruinTime X x D ω then rightLimit D b ω else D b ω) -
        rightLimit D a ω := by sorry
