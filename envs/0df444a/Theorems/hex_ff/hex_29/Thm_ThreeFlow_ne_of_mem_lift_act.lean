-- Prove2me | Theorems.hex_ff.hex_29.Thm_ThreeFlow_ne_of_mem_lift_act
-- name    : ThreeFlow.ne_of_mem_lift_act
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:31:45.13888+00:00
-- url     : https://prove2.me/theorems/ff29da97-8d61-5354-9f83-4dfaa26110eb
-- title:
--   Three Flow: ne of mem lift act
-- statement:
--   The Three Flow construction uses the ne of mem lift act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowForty.lean#L80-L80
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowForty.lean#L80-L80

module
public import Definitions.hex_69.hex_a0.Def_ThreeFlowLib_ThreeFlowLift
public import Definitions.hex_7f.hex_ea.Def_ThreeFlowLib_ThreeFlowForty
set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
variable {M : MG V E} {u a b x y : V} {p q e : E}

theorem ThreeFlow.ne_of_mem_lift_act (h : e ∈ (liftPair M u p q b).act) : e ≠ q := by sorry
