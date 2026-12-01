-- Prove2me | Theorems.hex_e7.hex_6b.Thm_ThreeFlow_Inst_solvable_of_loop
-- name    : ThreeFlow.Inst.solvable_of_loop
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:09:56.252565+00:00
-- url     : https://prove2.me/theorems/e76be56c-d3ca-5368-8ecd-7f7a4bbea3a1
-- title:
--   Inst: solvable of loop
-- statement:
--   **Reduction: deleting a loop.**
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowDelete.lean#L325-L338
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowDelete.lean#L325-L338

module
public import Definitions.hex_5d.hex_70.Def_ThreeFlowLib_ThreeFlowCut
public import Definitions.hex_f9.hex_c9.Def_ThreeFlowLib_ThreeFlowDelete
set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
open ThreeFlow.Inst

theorem ThreeFlow.Inst.solvable_of_loop {I : Inst V E} (ih : I.IH) (hI : I.Good) {e : E} (he : e ∈ I.M.act)
    (hloop : I.M.src e = I.M.tgt e) : I.Solvable := by sorry
