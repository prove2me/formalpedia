-- Prove2me | Theorems.hex_f2.hex_0a.Thm_ThreeFlow_Inst_neg_noTight
-- name    : ThreeFlow.Inst.neg_noTight
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:46:55.779996+00:00
-- url     : https://prove2.me/theorems/f20aa3a4-6c06-5931-820a-30230d2a204b
-- title:
--   Inst: neg no Tight
-- statement:
--   The Inst construction uses the neg no Tight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowStuck.lean#L211-L214
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowStuck.lean#L211-L214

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
variable {V E : Type*} [Fintype V]
open ThreeFlow.Inst
variable {I : Inst V E}

theorem ThreeFlow.Inst.neg_noTight (hR : I.NoTight) : I.neg.NoTight := by sorry
