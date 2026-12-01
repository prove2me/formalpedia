-- Prove2me | Theorems.hex_f1.hex_fe.Thm_LeanPool_DrossFractionalTriangleDecomposition_sum_truncated_cliques
-- name    : LeanPool.DrossFractionalTriangleDecomposition.sum_truncated_cliques
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T20:32:23.287601+00:00
-- url     : https://prove2.me/theorems/f1fe8b25-ce95-52f5-9509-dea5ae71f124
-- title:
--   Dross Fractional Triangle Decomposition: sum truncated cliques
-- statement:
--   The Dross Fractional Triangle Decomposition construction uses the sum truncated cliques property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/PeelingLift.lean#L43-L53
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/PeelingLift.lean#L43-L53

module
public import Definitions.hex_b3.hex_f1.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_PeelingDegree
public import Mathlib.Tactic.NormNum
public import Definitions.hex_1a.hex_ea.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_PeelingLift
set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem LeanPool.DrossFractionalTriangleDecomposition.sum_truncated_cliques (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset (Sym2 V)) (n : ℕ) (a : Finset V → ℝ) (e : Sym2 V) :
    (∑ t ∈ G.cliqueFinset n,
      if e ∈ triEdges t then (if t ∈ (G.deleteEdges S).cliqueFinset n then a t else 0) else 0) =
    ∑ t ∈ (G.deleteEdges S).cliqueFinset n, if e ∈ triEdges t then a t else 0 := by sorry
