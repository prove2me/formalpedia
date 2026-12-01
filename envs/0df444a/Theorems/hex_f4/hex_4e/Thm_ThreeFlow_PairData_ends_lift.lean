-- Prove2me | Theorems.hex_f4.hex_4e.Thm_ThreeFlow_PairData_ends_lift
-- name    : ThreeFlow.PairData.ends_lift
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:22:28.555949+00:00
-- url     : https://prove2.me/theorems/f44e6812-9ceb-5f13-9441-ae6a094546d6
-- title:
--   Pair Data: ends lift
-- statement:
--   The Pair Data construction uses the ends lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowLift.lean#L101-L108
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowLift.lean#L101-L108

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

theorem ThreeFlow.PairData.ends_lift (h : PairData M u p q a b) : Ends (liftPair M u p q b) p a b := by sorry
