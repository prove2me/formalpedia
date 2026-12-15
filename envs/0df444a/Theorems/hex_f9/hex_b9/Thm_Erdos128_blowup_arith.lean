-- Prove2me | Theorems.hex_f9.hex_b9.Thm_Erdos128_blowup_arith
-- name    : Erdos128.blowup_arith
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:46:32.264709+00:00
-- url     : https://prove2.me/theorems/f9b9d504-972a-5181-b8fc-7a329f26b42e
-- title:
--   The numerical heart of the argument
-- statement:
--   The numerical heart of the argument: with the class sizes normalised as in the module docstring, `t = ⌊n/2⌋ - (b₁ + b₄)` vertices fit in class 2, and `50·t·b₁ ≤ n²`.
--
--   _Role:_ part of the partial results on Erdős Problem 128 (erdosproblems.com/128, open): must a graph in which every ⌊n/2⌋ vertices span more than n²/50 edges contain a triangle? Here the conjecture is proved for graphs with a homomorphism to C₅ (blow-ups of C₅), with weighted slab lemmas towards the general case. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Problem128/Erdos128/Blowup.lean#L34-L50

import Mathlib
import Definitions.hex_ca.hex_8f.Def_E128_Blowup

open Erdos128
open SimpleGraph Finset

theorem Erdos128.blowup_arith (b0 b1 b2 b3 b4 : ℕ)
    (h3 : b2 + b4 ≤ b4 + b1)
    (h4 : b3 + b0 ≤ b4 + b1) (hle : b1 ≤ b4) (hs : 2 * (b1 + b4) + 1 < b0 + b1 + b2 + b3 + b4) :
    2 * ((b0 + b1 + b2 + b3 + b4) / 2 - (b1 + b4)) ≤ b2 ∧
      50 * (((b0 + b1 + b2 + b3 + b4) / 2 - (b1 + b4)) * b1) ≤ (b0 + b1 + b2 + b3 + b4) ^ 2 := by sorry
