-- Prove2me | Theorems.hex_fc.hex_d3.Thm_ThreeFlow_Inst_bs_W
-- name    : ThreeFlow.Inst.bs_W
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:31:23.85851+00:00
-- url     : https://prove2.me/theorems/fcd3fbfd-92fc-538f-8bec-e7e57fe1cdfa
-- title:
--   Inst: bs W
-- statement:
--   The Inst construction uses the bs W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowForty.lean#L458-L463
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowForty.lean#L458-L463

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
open ThreeFlow.Inst
variable {I : Inst V E}

theorem ThreeFlow.Inst.bs_W (hI : I.Good) : I.bs I.W = -I.β I.z := by sorry
