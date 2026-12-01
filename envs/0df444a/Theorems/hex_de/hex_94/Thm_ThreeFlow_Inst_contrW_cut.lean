-- Prove2me | Theorems.hex_de.hex_94.Thm_ThreeFlow_Inst_contrW_cut
-- name    : ThreeFlow.Inst.contrW_cut
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:11:51.192942+00:00
-- url     : https://prove2.me/theorems/de941b6b-936a-5918-99c8-350139930884
-- title:
--   Inst: contr W cut
-- statement:
--   The Inst construction uses the contr W cut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowContract.lean#L282-L285
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowContract.lean#L282-L285

module
public import Definitions.hex_f9.hex_c9.Def_ThreeFlowLib_ThreeFlowDelete
public import Definitions.hex_92.hex_e2.Def_ThreeFlowLib_ThreeFlowContract
set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
open ThreeFlow.Inst
variable {I : Inst V E} {A : Finset V} {a : V}

theorem ThreeFlow.Inst.contrW_cut (ha : a ∈ A) (hAW : A ⊆ I.W) {B : Finset V} (hB : B ⊆ (I.contrW A a).W) :
    (I.contrW A a).d B = I.d (expand A a B) := by sorry
