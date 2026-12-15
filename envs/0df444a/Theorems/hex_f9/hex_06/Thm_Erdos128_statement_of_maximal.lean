-- Prove2me | Theorems.hex_f9.hex_06.Thm_Erdos128_statement_of_maximal
-- name    : Erdos128.statement_of_maximal
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:46:24.355153+00:00
-- url     : https://prove2.me/theorems/f9064810-fc2c-5930-98c2-21e2d0c97ed2
-- title:
--   Reduction to maximal triangle-free graphs
-- statement:
--   **Reduction to maximal triangle-free graphs.** Erdős Problem 128 holds as soon as it holds for maximal triangle-free graphs: a triangle-free counterexample can always be completed to a maximal triangle-free counterexample on the same vertex set.
--
--   _Role:_ part of the partial results on Erdős Problem 128 (erdosproblems.com/128, open): must a graph in which every ⌊n/2⌋ vertices span more than n²/50 edges contain a triangle? Here the conjecture is proved for graphs with a homomorphism to C₅ (blow-ups of C₅), with weighted slab lemmas towards the general case. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Problem128/Erdos128/Basic.lean#L54-L63

import Mathlib
import Definitions.hex_b5.hex_5f.Def_E128_Basic

open Erdos128
open SimpleGraph

theorem Erdos128.statement_of_maximal
    (h : ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
      (∀ H', G ≤ H' → H'.CliqueFree 3 → H' = G) → ¬ DenseOnHalves G) :
    Statement := by sorry
