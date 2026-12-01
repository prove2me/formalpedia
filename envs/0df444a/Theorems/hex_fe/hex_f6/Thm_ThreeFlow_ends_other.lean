-- Prove2me | Theorems.hex_fe.hex_f6.Thm_ThreeFlow_ends_other
-- name    : ThreeFlow.ends_other
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:31:12.998052+00:00
-- url     : https://prove2.me/theorems/fef64c96-c71d-5ed6-a02c-08f60130b832
-- title:
--   Three Flow: ends other
-- statement:
--   The Three Flow construction uses the ends other property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowForty.lean#L420-L430
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowForty.lean#L420-L430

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

theorem ThreeFlow.ends_other {M : MG V E} {u : V} {e : E} (he : e ∈ M.cut {u}) :
    Ends M e u (other M u e) ∧ other M u e ≠ u := by sorry
