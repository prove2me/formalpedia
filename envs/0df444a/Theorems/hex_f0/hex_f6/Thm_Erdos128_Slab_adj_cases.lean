-- Prove2me | Theorems.hex_f0.hex_f6.Thm_Erdos128_Slab_adj_cases
-- name    : Erdos128.Slab.adj_cases
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:46:51.735014+00:00
-- url     : https://prove2.me/theorems/f0f613f9-ae53-5e2f-90f5-59fd6ebc450f
-- title:
--   Every edge either folds onto an edge of C₅ or joins U to the outside of C
-- statement:
--   Every edge either folds onto an edge of `C₅` or joins `U` to the outside of `C`.
--
--   _Role:_ part of the partial results on Erdős Problem 128 (erdosproblems.com/128, open): must a graph in which every ⌊n/2⌋ vertices span more than n²/50 edges contain a triangle? Here the conjecture is proved for graphs with a homomorphism to C₅ (blow-ups of C₅), with weighted slab lemmas towards the general case. The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Problem128/Erdos128/Slab.lean#L233-L262

import Mathlib
import Definitions.hex_bd.hex_02.Def_E128_Slab

open Erdos128
open Erdos128.Slab
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (c : Fin 5 → V)
variable {G c}

theorem Erdos128.Slab.adj_cases (hG : G.CliqueFree 3) (hC : IsInducedC5 G c) (i : Fin 5) {u v : V}
    (huv : G.Adj u v) :
    (fold G c i v = fold G c i u + 1 ∨ fold G c i u = fold G c i v + 1) ∨
      (u ∈ U G c ∧ v ∉ cyc c) ∨ (v ∈ U G c ∧ u ∉ cyc c) := by sorry
