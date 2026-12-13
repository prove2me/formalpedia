-- Prove2me | Theorems.hex_f8.hex_fb.Thm_RefractedLevy2010_Bridges_bvRefractedTranslatedLowerMark
-- name    : RefractedLevy2010.Bridges.bvRefractedTranslatedLowerMark
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T13:15:35.379884+00:00
-- url     : https://prove2.me/theorems/f8fba3d7-1335-53df-b0f3-aaaa54f31099
-- title:
--   Exact translated scale mark at the lower refraction threshold
-- statement:
--   Translate the reserve and stopping levels together, then apply the exact lower-mark convolution for the original scale.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology Classical
noncomputable section

theorem RefractedLevy2010.Bridges.bvRefractedTranslatedLowerMark {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous]
    (X : SpectrallyNegativeLevy P 𝓕) (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ b q a x y : ℝ) (hδ : Standing X δ) (hBV : X.BoundedVariation) (hq : 0 ≤ q)
    (hy : y ≤ b) (hbx : b ≤ x) (hxa : x ≤ a) (hba : b < a)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hV : IsScale (fun θ => X.ψ θ-δ*θ) q V)
    (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U) :
    (∫ ω, if lower U b ω < upper U a ω then
      Real.exp (-q*(lower U b ω).toReal)*W (U (lower U b ω).toNNReal ω-y) else 0 ∂P) =
      w W V δ b x y - V (x-b)/V (a-b)*w W V δ b a y  := by sorry
