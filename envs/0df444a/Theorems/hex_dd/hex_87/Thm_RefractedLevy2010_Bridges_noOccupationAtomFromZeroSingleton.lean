-- Prove2me | Theorems.hex_dd.hex_87.Thm_RefractedLevy2010_Bridges_noOccupationAtomFromZeroSingleton
-- name    : RefractedLevy2010.Bridges.noOccupationAtomFromZeroSingleton
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T10:31:32.651912+00:00
-- url     : https://prove2.me/theorems/dd87cef7-ecfc-553e-b8bb-d32d15806601
-- title:
--   No fixed-level occupation atom from zero singleton occupation
-- statement:
--   The discounted integrand is strictly positive at equality. Fubini implies that a zero integral of a singleton forces atom-free one-time laws for almost every positive time.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal

theorem RefractedLevy2010.Bridges.noOccupationAtomFromZeroSingleton {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U : ℝ≥0 → Ω → ℝ) (hU : Regular U) (q a : ℝ)
    (hzero : occupation P U q (fun _ => ⊤) {a} = 0) :
    NoOccupationAtom P U a  := by sorry
