-- Prove2me | Theorems.hex_db.hex_85.Thm_ThreeFlow_Inst_solvable_of_good
-- name    : ThreeFlow.Inst.solvable_of_good
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:48:09.647155+00:00
-- url     : https://prove2.me/theorems/db85a9fa-b120-5e2e-b3f8-7195e40f2c08
-- title:
--   Inst: solvable of good
-- statement:
--   Every good instance is solvable.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowMain.lean#L79-L82
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowMain.lean#L79-L82

module
public import Definitions.hex_bb.hex_76.Def_ThreeFlowLib_ThreeFlowStuck
public import Definitions.hex_29.hex_29.Def_ThreeFlowLib_ThreeFlowMain
set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
open ThreeFlow.Inst
variable {V E : Type*} [Fintype V]

theorem ThreeFlow.Inst.solvable_of_good (I : Inst V E) (h : I.Good) : I.Solvable := by sorry
