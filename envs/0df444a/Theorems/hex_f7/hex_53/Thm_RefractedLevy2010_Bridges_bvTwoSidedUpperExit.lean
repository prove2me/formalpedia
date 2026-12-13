-- Prove2me | Theorems.hex_f7.hex_53.Thm_RefractedLevy2010_Bridges_bvTwoSidedUpperExit
-- name    : RefractedLevy2010.Bridges.bvTwoSidedUpperExit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T12:49:12.845867+00:00
-- url     : https://prove2.me/theorems/f7533aba-7744-5e08-b762-b8b765b9e0c5
-- title:
--   Exact bounded-variation two-sided upper exit, including endpoints
-- statement:
--   Solve the below- and above-threshold restart equations, prove zero for negative restarting reserves, and use the classical boundary when the upper barrier is the threshold.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 850000

theorem RefractedLevy2010.Bridges.bvTwoSidedUpperExit {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous] (X : SpectrallyNegativeLevy P 𝓕)
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ b q a x : ℝ) (hδ : Standing X δ) (hBV : X.BoundedVariation) (hq : 0 ≤ q)
    (ha : 0 < a) (hx : 0 ≤ x) (hxa : x ≤ a) (hb : 0 ≤ b) (hba : b ≤ a)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W) (hV : IsScale (fun θ => X.ψ θ-δ*θ) q V)
    (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U) :
    exitValue P q (upper U a) {ω | upper U a ω < lower U 0 ω} =
      w W V δ b x 0 / w W V δ b a 0  := by sorry
