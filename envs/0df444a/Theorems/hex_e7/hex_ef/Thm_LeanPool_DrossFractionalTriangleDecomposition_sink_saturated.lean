-- Prove2me | Theorems.hex_e7.hex_ef.Thm_LeanPool_DrossFractionalTriangleDecomposition_sink_saturated
-- name    : LeanPool.DrossFractionalTriangleDecomposition.sink_saturated
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T20:24:25.936421+00:00
-- url     : https://prove2.me/theorems/e7ef20af-d8e4-5868-b1b4-a944422b17cd
-- title:
--   Dross Fractional Triangle Decomposition: sink saturated
-- statement:
--   If the flow meets the demand, every real-edge sink arc is saturated.
--
--   Source: https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/FlowSaturation.lean#L132-L169
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/FlowSaturation.lean#L132-L169

module
public import Definitions.hex_cd.hex_05.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_DrossNetwork
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Definitions.hex_4f.hex_10.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_FlowSaturation
set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [DecidableEq V]

theorem LeanPool.DrossFractionalTriangleDecomposition.sink_saturated (G : SimpleGraph V) [DecidableRel G.Adj] (wΔ : ℝ)
    [Fintype V]
    (hbal : ∑ e ∈ G.edgeFinset, ((triThrough G e : ℝ) * wΔ - 1) = 0)
    (F : Contrib.MaxFlowMinCut.Flow (drossNet G wΔ)) (hF : F.value = demand G wΔ) :
    ∀ e ∈ G.edgeFinset,
      F.f (Ghat.edge e) Ghat.snk = max (1 - (triThrough G e : ℝ) * wΔ) 0 := by sorry
