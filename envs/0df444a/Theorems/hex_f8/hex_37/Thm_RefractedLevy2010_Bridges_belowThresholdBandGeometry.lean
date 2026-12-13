-- Prove2me | Theorems.hex_f8.hex_37.Thm_RefractedLevy2010_Bridges_belowThresholdBandGeometry
-- name    : RefractedLevy2010.Bridges.belowThresholdBandGeometry
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T12:56:35.950937+00:00
-- url     : https://prove2.me/theorems/f837ca9b-f3b4-577e-b2cb-52cea4d02213
-- title:
--   Below-threshold band clocks and exact attained restart level
-- statement:
--   Compare classical and refracted paths until the threshold; use nonpositive jumps to identify the exact finite crossing level.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology

theorem RefractedLevy2010.Bridges.belowThresholdBandGeometry {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ b x a : ℝ) (hδ : 0 ≤ δ) (hx : 0 ≤ x) (hxb : x ≤ b) (hb : 0 < b) (hba : b < a)
    (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U) :
    let Y := baseProcess X x
    ∀ᵐ ω ∂P,
      upper U b ω = upper Y b ω ∧
      (upper U b ω < min (lower U 0 ω) (upper U a ω) ↔ upper Y b ω < lower Y 0 ω) ∧
      (upper U b ω < min (lower U 0 ω) (upper U a ω) →
        U (upper U b ω).toNNReal ω = b) ∧
      min (upper U b ω) (min (lower U 0 ω) (upper U a ω)) =
        min (lower Y 0 ω) (upper Y b ω) ∧
      ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ upper U b ω → U t ω = Y t ω  := by sorry
