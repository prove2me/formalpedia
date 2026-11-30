-- Prove2me | Theorems.hex_ed.hex_7c.Thm_Kyprianou_Ch05_WorkerF_extendedExponentNonnegative
-- name    : Kyprianou.Ch05.WorkerF.extendedExponentNonnegative
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T20:27:37.24396+00:00
-- url     : https://prove2.me/theorems/ed7cff94-56bf-4daa-9b9a-d46433a0e79d
-- title:
--   extendedExponentNonnegative
-- statement:
--   Nonnegative corrected tails imply nonnegativity of the constant term.
-- source:
--   Kyprianou (2006), Exercise 5.8

import Mathlib
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch05.WorkerF.extendedExponentNonnegative
    (c : ℝ) (J : ℝ → ℝ) (hJ : Tendsto J atTop (nhds 0))
    (hpos : ∀ᶠ u in atTop, 0 ≤ c+J u) : 0 ≤ c  := by
  sorry
