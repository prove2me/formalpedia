-- Prove2me | Theorems.hex_f5.hex_65.Thm_LeanPool_DrossFractionalTriangleDecomposition_tri_eq_edge_union
-- name    : LeanPool.DrossFractionalTriangleDecomposition.tri_eq_edge_union
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T20:24:52.601217+00:00
-- url     : https://prove2.me/theorems/f565d0ab-d0b9-5a87-a4e9-3e234d68a172
-- title:
--   Dross Fractional Triangle Decomposition: tri eq edge union
-- statement:
--   The Dross Fractional Triangle Decomposition construction uses the tri eq edge union property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/DoubleCount.lean#L163-L204
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/DoubleCount.lean#L163-L204

module
public import Definitions.hex_4f.hex_10.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_FlowSaturation
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Definitions.hex_22.hex_be.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_DoubleCount
set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem LeanPool.DrossFractionalTriangleDecomposition.tri_eq_edge_union (G : SimpleGraph V) [DecidableRel G.Adj] {t : Finset V}
    {e e2 : Sym2 V} (htc : t ∈ G.cliqueFinset 3) (het : e ∈ triEdges t)
    (he2 : e2 ∈ (triEdges t).erase e) : e.toFinset ∪ e2.toFinset = t := by sorry
