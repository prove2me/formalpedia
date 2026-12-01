-- Prove2me | Theorems.hex_dd.hex_01.Thm_LeanPool_DrossFractionalTriangleDecomposition_dross_fractional_small
-- name    : LeanPool.DrossFractionalTriangleDecomposition.dross_fractional_small
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T20:30:21.361875+00:00
-- url     : https://prove2.me/theorems/dd0193fe-7000-5237-87a8-86993aab9613
-- title:
--   Dross Fractional Triangle Decomposition: dross fractional small
-- statement:
--   Dross's fractional triangle decomposition for graphs of order below twenty.
--
--   Source: https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/SmallCase.lean#L25-L39
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/SmallCase.lean#L25-L39

module
public import Definitions.hex_e8.hex_17.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_CompleteCase
public import Definitions.hex_4a.hex_63.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_SmallCase
set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem LeanPool.DrossFractionalTriangleDecomposition.dross_fractional_small (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : 9 * Fintype.card V ≤ 10 * G.minDegree)
    (hlt : Fintype.card V < 20) : FractionalTriangleDecomp G := by sorry
