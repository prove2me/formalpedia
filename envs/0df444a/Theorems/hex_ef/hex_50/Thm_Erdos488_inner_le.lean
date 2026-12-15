-- Prove2me | Theorems.hex_ef.hex_50.Thm_Erdos488_inner_le
-- name    : Erdos488.inner_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:39:08.113926+00:00
-- url     : https://prove2.me/theorems/ef501a9e-6964-582d-9402-b3fd614d6e16
-- title:
--   For u ≥ 66001, the weights 1/T over T < u ≤ 67T - 1 sum to less than 4.25
-- statement:
--   For `u ≥ 66001`, the weights `1/T` over `T < u ≤ 67T - 1` sum to less than `4.25`.
--
--   _Role:_ part of a proof that Erdős Problem 488 (erdosproblems.com/488) has a negative answer, via a counterexample built from 61-smooth numbers; `Statement` is the formal-conjectures statement `erdos_488`. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Problem488/Erdos488/Analytic.lean#L58-L87

import Mathlib
import Definitions.hex_0a.hex_2e.Def_E488_Analytic

open Finset Real
open scoped Classical
open Erdos488

theorem Erdos488.inner_le {u : ℕ} (hu : 66001 ≤ u) (s : Finset ℕ) :
    ∑ T ∈ s, (if T < u ∧ u + 1 ≤ 67 * T then 1 / (T : ℝ) else 0) ≤ 4.25 := by sorry
