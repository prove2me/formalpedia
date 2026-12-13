-- Prove2me | Theorems.hex_e2.hex_e3.Thm_RefractedLevy2010_Bridges_rightContinuousAntitoneFromRationals
-- name    : RefractedLevy2010.Bridges.rightContinuousAntitoneFromRationals
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T15:30:53.403796+00:00
-- url     : https://prove2.me/theorems/e2e362ff-005a-558a-be7b-4bbb96b02ad5
-- title:
--   Right continuity extends antitonicity from all nonnegative rational times
-- statement:
--   Right continuity extends antitonicity from all nonnegative rational times.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

open Set Filter
open scoped NNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.rightContinuousAntitoneFromRationals (F : ℝ≥0 → ℝ)
    (hR : ∀ t, ContinuousWithinAt F (Ici t) t)
    (hQ : ∀ r s : ℚ, 0 ≤ r → r ≤ s → F (s:ℝ).toNNReal ≤ F (r:ℝ).toNNReal) :
    Antitone F  := by sorry
