-- Prove2me | Theorems.hex_dc.hex_92.Thm_ThreeFlow_Inst_delete_measure
-- name    : ThreeFlow.Inst.delete_measure
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:07:41.697494+00:00
-- url     : https://prove2.me/theorems/dc92c3c7-147e-5d69-b032-c65d02934ec9
-- title:
--   Inst: delete measure
-- statement:
--   The Inst construction uses the delete measure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowDelete.lean#L241-L248
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowDelete.lean#L241-L248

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

theorem ThreeFlow.Inst.delete_measure {I : Inst V E} (hI : I.Good) {e : E} (he : e ∈ I.M.act) (s : ZMod 3) :
    (I.delete e s).measure < I.measure := by sorry
