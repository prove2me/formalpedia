-- Prove2me | Theorems.hex_f8.hex_b1.Thm_Erdos1182_greedy_isContained
-- name    : Erdos1182.greedy_isContained
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:56:41.714633+00:00
-- url     : https://prove2.me/theorems/f8b1fee2-18f6-5f01-b163-4487c8b3d4e7
-- title:
--   Greedy embedding of a graph with bounded back-degree
-- statement:
--   Let `G` be a graph on `V` with a ranking `rank : V → ℕ` such that adjacent vertices have different ranks and every vertex has at most `b` neighbours of smaller rank, and let `H` be a graph on `W` in which every vertex is non-adjacent to at most `d` other vertices. If `|V| + b·d` does not exceed the number of vertices of `H` (exact hypothesis in the Lean statement), then `G` embeds in `H`, embedding the vertices greedily in order of rank.
--
--   _Role:_ the embedding step of Chvátal's argument for Erdős Problem 1182 (erdosproblems.com/1182). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Problem1182/Erdos1182/Greedy.lean#L22-L94

import Mathlib

open Finset
variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

theorem Erdos1182.greedy_isContained (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj]
    [DecidableRel H.Adj]
    (rank : V → ℕ) (b d : ℕ)
    (hrank : ∀ u v, G.Adj u v → rank u ≠ rank v)
    (hback : ∀ v, (univ.filter (fun w => G.Adj v w ∧ rank w < rank v)).card ≤ b)
    (hnon : ∀ x, (univ.filter (fun y => y ≠ x ∧ ¬ H.Adj x y)).card ≤ d)
    (hcard : Fintype.card V + b * d ≤ Fintype.card W) :
    G.IsContained H := by sorry
