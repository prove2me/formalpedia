-- Prove2me | Theorems.hex_fd.hex_49.Thm_RefractedLevy2010_Bridges_tiltedScaleMonotone
-- name    : RefractedLevy2010.Bridges.tiltedScaleMonotone
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T12:56:35.984261+00:00
-- url     : https://prove2.me/theorems/fd497437-60d3-5b73-ac55-07719ba3f5ee
-- title:
--   The positively tilted scale is monotone by comparison of exit clocks
-- statement:
--   Compare the discounted two-sided and one-sided upper exit identities on the same path.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology Classical
noncomputable section

theorem RefractedLevy2010.Bridges.tiltedScaleMonotone {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hX : ¬ (X.BoundedVariation ∧ X.drift ≤ 0))
    (q : ℝ) (hq : 0 ≤ q) (p : ℝ) (hp : IsRoot X.ψ q p)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W) :
    Monotone (fun x : ℝ => Real.exp (-p*x)*W x)  := by sorry
