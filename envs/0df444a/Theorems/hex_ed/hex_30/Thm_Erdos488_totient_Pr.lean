-- Prove2me | Theorems.hex_ed.hex_30.Thm_Erdos488_totient_Pr
-- name    : Erdos488.totient_Pr
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:38:56.109322+00:00
-- url     : https://prove2.me/theorems/ed3027c1-6239-5c03-aeb4-3456f01a943c
-- title:
--   φ(P) = P·W
-- statement:
--   `φ(P) = P·W`.
--
--   _Role:_ part of a proof that Erdős Problem 488 (erdosproblems.com/488) has a negative answer, via a counterexample built from 61-smooth numbers; `Statement` is the formal-conjectures statement `erdos_488`. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Problem488/Erdos488/Counting.lean#L45-L69

import Mathlib
import Definitions.hex_37.hex_7a.Def_E488_Counting

open Finset
open scoped Classical
open Erdos488

theorem Erdos488.totient_Pr : (Nat.totient Pr : ℝ) = Pr * W := by sorry
