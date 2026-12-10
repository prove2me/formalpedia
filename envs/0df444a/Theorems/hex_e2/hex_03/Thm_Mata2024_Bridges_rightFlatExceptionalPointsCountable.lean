-- Prove2me | Theorems.hex_e2.hex_03.Thm_Mata2024_Bridges_rightFlatExceptionalPointsCountable
-- name    : Mata2024.Bridges.rightFlatExceptionalPointsCountable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:13:55.28916+00:00
-- url     : https://prove2.me/theorems/e203e199-2d44-5074-b922-85473b820539
-- title:
--   Right Flat Exceptional Points Countable
-- statement:
--   Right Flat Exceptional Points Countable. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.rightFlatExceptionalPointsCountable (S : ℝ→ℝ) (hS : Monotone S) (A : Set ℝ)
    (hFlat : ∀ t ∈ A, ∃ u>t, S u = S t) :
    {t ∈ A | ¬ ∃ q : ℚ, (q:ℝ) < t ∧ S q = S t}.Countable := by sorry
