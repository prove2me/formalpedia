-- Prove2me | Theorems.hex_e1.hex_44.Thm_ThreeFlow_Inst_eq_singleton_of_card
-- name    : ThreeFlow.Inst.eq_singleton_of_card
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:33:52.328549+00:00
-- url     : https://prove2.me/theorems/e144c857-4b0e-5403-b162-75a1a73b553c
-- title:
--   Inst: eq singleton of card
-- statement:
--   The Inst construction uses the eq singleton of card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowFlip.lean#L140-L143
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowFlip.lean#L140-L143

module
public import Definitions.hex_7f.hex_ea.Def_ThreeFlowLib_ThreeFlowForty
public import Definitions.hex_f4.hex_ed.Def_ThreeFlowLib_ThreeFlowFlip
set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
open ThreeFlow.Inst
variable {I : Inst V E}

theorem ThreeFlow.Inst.eq_singleton_of_card {A : Finset V} (hne : A.Nonempty) (h : ¬ 2 ≤ A.card) {x : V}
    (hx : x ∈ A) : A = {x} := by sorry
