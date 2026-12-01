-- Prove2me | Theorems.hex_fe.hex_36.Thm_ThreeFlow_agreeOff_delE
-- name    : ThreeFlow.agreeOff_delE
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:07:23.106571+00:00
-- url     : https://prove2.me/theorems/fe36b14f-ecfe-525d-9c4f-d92366912e39
-- title:
--   Three Flow: agree Off del E
-- statement:
--   The Three Flow construction uses the agree Off del E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowDelete.lean#L165-L168
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowDelete.lean#L165-L168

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

theorem ThreeFlow.agreeOff_delE (M : MG V E) (e : E) : AgreeOff M (delE M e) {e} := by sorry
