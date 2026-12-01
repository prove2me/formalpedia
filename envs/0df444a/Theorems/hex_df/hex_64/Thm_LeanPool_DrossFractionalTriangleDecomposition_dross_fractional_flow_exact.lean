-- Prove2me | Theorems.hex_df.hex_64.Thm_LeanPool_DrossFractionalTriangleDecomposition_dross_fractional_flow_exact
-- name    : LeanPool.DrossFractionalTriangleDecomposition.dross_fractional_flow_exact
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T20:32:37.928126+00:00
-- url     : https://prove2.me/theorems/df64aaea-186f-5135-aa5a-cc441b86c98a
-- title:
--   Dross Fractional Triangle Decomposition: dross fractional flow exact
-- statement:
--   Dross's theorem at the exact `9/10` minimum-degree threshold.
--
--   Source: https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Main.lean#L26-L47
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Main.lean#L26-L47

module
public import Definitions.hex_1a.hex_ea.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_PeelingLift
public import Definitions.hex_cd.hex_40.Def_LeanPool_DrossFractionalTriangleDecomposition_Main
set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem LeanPool.DrossFractionalTriangleDecomposition.dross_fractional_flow_exact (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : 9 * Fintype.card V ≤ 10 * G.minDegree) :
    FractionalTriangleDecomp G := by sorry
