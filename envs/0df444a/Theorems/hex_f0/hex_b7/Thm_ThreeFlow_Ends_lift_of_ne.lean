-- Prove2me | Theorems.hex_f0.hex_b7.Thm_ThreeFlow_Ends_lift_of_ne
-- name    : ThreeFlow.Ends.lift_of_ne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:30:32.67251+00:00
-- url     : https://prove2.me/theorems/f0b79e26-4bb6-563f-b264-ed85a2f34f75
-- title:
--   Ends: lift of ne
-- statement:
--   The Ends construction uses the lift of ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowForty.lean#L68-L72
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowForty.lean#L68-L72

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

theorem ThreeFlow.Ends.lift_of_ne (h : Ends M e x y) (hp : e ≠ p) (hq : e ≠ q) :
    Ends (liftPair M u p q b) e x y := by sorry
