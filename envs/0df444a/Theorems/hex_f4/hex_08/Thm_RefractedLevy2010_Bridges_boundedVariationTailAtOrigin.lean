-- Prove2me | Theorems.hex_f4.hex_08.Thm_RefractedLevy2010_Bridges_boundedVariationTailAtOrigin
-- name    : RefractedLevy2010.Bridges.boundedVariationTailAtOrigin
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T16:05:54.839552+00:00
-- url     : https://prove2.me/theorems/f408bde9-088d-54a2-963f-00794c33cc19
-- title:
--   Exact negative jump-tail Laplace integral in bounded variation
-- statement:
--   Exact negative jump-tail Laplace integral in bounded variation.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal
noncomputable section

theorem RefractedLevy2010.Bridges.boundedVariationTailAtOrigin {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hBV : X.BoundedVariation) (r : ℝ) (hr : 0<r) :
    let A (y : ℝ) := (X.ν (Iio (-y))).toReal
    IntegrableOn (fun y=>Real.exp (-r*y)*A y) (Ioi 0) ∧
    (∫ y in Ioi (0:ℝ),Real.exp (-r*y)*A y) = X.drift-X.ψ r/r  := by sorry
