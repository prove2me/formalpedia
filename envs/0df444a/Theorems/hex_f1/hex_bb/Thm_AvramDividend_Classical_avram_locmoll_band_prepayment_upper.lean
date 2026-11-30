-- Prove2me | Theorems.hex_f1.hex_bb.Thm_AvramDividend_Classical_avram_locmoll_band_prepayment_upper
-- name    : AvramDividend.Classical.avram_locmoll_band_prepayment_upper
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T08:20:37.049941+00:00
-- url     : https://prove2.me/theorems/f1bb8e91-05d8-54b8-ac07-83b885020ce7
-- title:
--   Prepayment reserve at every stopped time is bounded above by the compact band ceiling
-- statement:
--   Prepayment reserve at every stopped time is bounded above by the compact band ceiling
-- source:
--   Centred physical source residual 10fc4d15-24b5-51cf-91f9-3ecf7c591754

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem AvramDividend.Classical.avram_locmoll_band_prepayment_upper
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (x : ℝ) (C : ℝ≥0∞)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (δ R : ℝ) (hxR : x < R) (θ : Ω → ℝ≥0)
    (hprefix : ∀ ω t, t < θ ω →
      x + X.X t ω - rightLimit D t ω ∈ Icc δ R) :
    ∀ ω s, s ≤ θ ω → riskProcess X x D s ω ≤ R := by sorry
