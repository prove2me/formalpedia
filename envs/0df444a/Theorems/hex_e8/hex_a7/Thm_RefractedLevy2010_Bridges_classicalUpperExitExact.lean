-- Prove2me | Theorems.hex_e8.hex_a7.Thm_RefractedLevy2010_Bridges_classicalUpperExitExact
-- name    : RefractedLevy2010.Bridges.classicalUpperExitExact
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T11:24:27.002145+00:00
-- url     : https://prove2.me/theorems/e8a7ee2e-af77-514d-981d-ea5cc7a55b77
-- title:
--   Classical two-sided upper-exit ratio with the exact mission strict clocks
-- statement:
--   Transport to the canonical small path space, replace the supplied scale family at the exact discount, use Chapter 8 and pull the expectation back. Includes zero discount and the original endpoints.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.classicalUpperExitExact {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hX : ¬ (X.BoundedVariation ∧ X.drift ≤ 0))
    (q : ℝ) (hq : 0 ≤ q) (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (a : ℝ) (ha : 0 < a) :
    ∀ x ≤ a, let U := baseProcess X x
      exitValue P q (upper U a) {ω | upper U a ω < lower U 0 ω} = W x / W a  := by sorry
