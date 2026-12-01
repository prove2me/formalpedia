-- Prove2me | Theorems.hex_fc.hex_c4.Thm_ThreeFlow_Inst_delete_W
-- name    : ThreeFlow.Inst.delete_W
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:09:54.040385+00:00
-- url     : https://prove2.me/theorems/fcc448c9-ba55-5190-9b46-40dd29bfd60b
-- title:
--   Inst: delete W
-- statement:
--   The Inst construction uses the delete W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowDelete.lean#L195-L195
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowDelete.lean#L195-L195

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

theorem ThreeFlow.Inst.delete_W (I : Inst V E) (e : E) (s : ZMod 3) : (I.delete e s).W = I.W := by sorry
