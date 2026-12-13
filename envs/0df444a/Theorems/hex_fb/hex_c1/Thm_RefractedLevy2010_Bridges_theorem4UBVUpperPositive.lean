-- Prove2me | Theorems.hex_fb.hex_c1.Thm_RefractedLevy2010_Bridges_theorem4UBVUpperPositive
-- name    : RefractedLevy2010.Bridges.theorem4UBVUpperPositive
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T14:08:46.185623+00:00
-- url     : https://prove2.me/theorems/fbc15de2-f432-575b-bb0c-5e24c87d9370
-- title:
--   Positive-discount two-sided upper exit in unbounded variation
-- statement:
--   Identify the discounted upper-before-lower exit of the actual refracted path with the exact scale ratio in unbounded variation at positive discount, when the refraction threshold is below the upper level.
-- source:
--   Kyprianou and Loeffen (2010), Refracted Lévy processes, Theorem 4.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open RefractedLevy2010
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

theorem RefractedLevy2010.Bridges.theorem4UBVUpperPositive
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ : ℝ) (hδ : Standing X δ)
    (b x : ℝ) (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U)
    (q : ℝ) (hq : 0 < q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hV : IsScale (fun θ => X.ψ θ - δ*θ) q V)
    (a : ℝ) (ha : 0 < a) (hx : 0 ≤ x) (hxa : x ≤ a)
    (hb : 0 ≤ b) (hba : b < a) (hUBV : ¬ X.BoundedVariation) :
    exitValue P q (upper U a) {ω | upper U a ω < lower U 0 ω} =
      w W V δ b x 0 / w W V δ b a 0 := by sorry
