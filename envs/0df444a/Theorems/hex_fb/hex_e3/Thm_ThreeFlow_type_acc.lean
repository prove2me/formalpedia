-- Prove2me | Theorems.hex_fb.hex_e3.Thm_ThreeFlow_type_acc
-- name    : ThreeFlow.type_acc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:46:19.742953+00:00
-- url     : https://prove2.me/theorems/fbe3d1f5-2c73-5425-8c93-16c6e030dee1
-- title:
--   Three Flow: type acc
-- statement:
--   The Three Flow construction uses the type acc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowStuck.lean#L29-L33
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowStuck.lean#L29-L33

module
public import Definitions.hex_bc.hex_6e.Def_ThreeFlowLib_ThreeFlowFive
public import Definitions.hex_bb.hex_76.Def_ThreeFlowLib_ThreeFlowStuck
set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow

theorem ThreeFlow.type_acc {d : ℕ} {b : ZMod 3} (h : (d = 5 ∧ b = 1) ∨ (d = 6 ∧ b = -1)) :
    CutOK (d - 1) (b - 1) := by sorry
