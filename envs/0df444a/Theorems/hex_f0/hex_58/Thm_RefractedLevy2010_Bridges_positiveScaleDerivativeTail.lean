-- Prove2me | Theorems.hex_f0.hex_58.Thm_RefractedLevy2010_Bridges_positiveScaleDerivativeTail
-- name    : RefractedLevy2010.Bridges.positiveScaleDerivativeTail
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T13:10:04.873349+00:00
-- url     : https://prove2.me/theorems/f05848f1-5ba7-5ed9-8696-a832c2f0fcad
-- title:
--   Positive weighted scale derivative tail without smoothness assumptions
-- statement:
--   Compare to the unweighted derivative on a finite subinterval where the absolutely continuous scale grows.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.positiveScaleDerivativeTail {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hX : ¬ (X.BoundedVariation ∧ X.drift ≤ 0))
    (q b r : ℝ) (hq : 0 ≤ q) (hb : 0 ≤ b) (hr : 0 ≤ r)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hInc : ∃ x > b, W b < W x)
    (hI : IntegrableOn (fun z => Real.exp (-r*z)*deriv W z) (Ioi b)) :
    0 < tailLaplace (deriv W) r b  := by sorry
