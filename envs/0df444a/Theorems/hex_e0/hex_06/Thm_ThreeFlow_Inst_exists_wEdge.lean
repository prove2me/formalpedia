-- Prove2me | Theorems.hex_e0.hex_06.Thm_ThreeFlow_Inst_exists_wEdge
-- name    : ThreeFlow.Inst.exists_wEdge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:46:19.669612+00:00
-- url     : https://prove2.me/theorems/e0060a9c-6f8a-50e8-8cfa-3c5b3c158e8f
-- title:
--   Inst: exists w Edge
-- statement:
--   A non-root vertex `x` whose degree is at least the degree of `W` has an edge to another
--   non-root vertex.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowStuck.lean#L51-L66
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowStuck.lean#L51-L66

module
public import Definitions.hex_bc.hex_6e.Def_ThreeFlowLib_ThreeFlowFive
public import Definitions.hex_bb.hex_76.Def_ThreeFlowLib_ThreeFlowStuck
set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
open ThreeFlow.Inst
variable {I : Inst V E}

theorem ThreeFlow.Inst.exists_wEdge (hI : I.Good) (hW2 : 2 ≤ I.W.card) {x : V} (hx : x ∈ I.W)
    (hd : I.d I.W ≤ I.d {x}) : (wEdges I x).Nonempty := by sorry
