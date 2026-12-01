-- Prove2me | Theorems.hex_e8.hex_a3.Thm_ThreeFlow_Ends_ne_of_loopfree
-- name    : ThreeFlow.Ends.ne_of_loopfree
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:22:54.925241+00:00
-- url     : https://prove2.me/theorems/e8a3a1a5-21c9-5b9f-93dd-accbc938ee42
-- title:
--   Ends: ne of loopfree
-- statement:
--   The Ends construction uses the ne of loopfree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowLift.lean#L70-L73
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowLift.lean#L70-L73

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
variable {M : MG V E} {e : E} {a b : V}

theorem ThreeFlow.Ends.ne_of_loopfree (h : Ends M e a b) (hl : M.src e ≠ M.tgt e) : a ≠ b := by sorry
