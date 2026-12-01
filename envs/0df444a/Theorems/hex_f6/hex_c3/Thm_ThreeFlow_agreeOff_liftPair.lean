-- Prove2me | Theorems.hex_f6.hex_c3.Thm_ThreeFlow_agreeOff_liftPair
-- name    : ThreeFlow.agreeOff_liftPair
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:22:31.306671+00:00
-- url     : https://prove2.me/theorems/f6c34443-899f-5348-8284-ce7206d28e0f
-- title:
--   Three Flow: agree Off lift Pair
-- statement:
--   The Three Flow construction uses the agree Off lift Pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowLift.lean#L95-L99
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowLift.lean#L95-L99

module
public import Definitions.hex_a5.hex_5c.Def_ThreeFlowLib_ThreeFlowMove
public import Definitions.hex_69.hex_a0.Def_ThreeFlowLib_ThreeFlowLift
set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
variable {M : MG V E} {u a b : V} {p q : E}

theorem ThreeFlow.agreeOff_liftPair (M : MG V E) (u : V) (p q : E) (b : V) :
    AgreeOff M (liftPair M u p q b) {p, q} := by sorry
