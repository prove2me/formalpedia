-- Prove2me | Theorems.hex_f8.hex_ed.Thm_ThreeFlow_Inst_FortyData_ebtw_eq
-- name    : ThreeFlow.Inst.FortyData.ebtw_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:30:59.894153+00:00
-- url     : https://prove2.me/theorems/f8ed2e3e-45dd-5f1b-ab43-075358191658
-- title:
--   Forty Data: ebtw eq
-- statement:
--   The Forty Data construction uses the ebtw eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowForty.lean#L208-L247
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowForty.lean#L208-L247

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
variable {I : Inst V E} {u a1 b1 a2 b2 : V} {p1 q1 p2 q2 : E}
open ThreeFlow.Inst.FortyData
variable (hF : FortyData I u p1 q1 a1 b1 p2 q2 a2 b2)
include hF

theorem ThreeFlow.Inst.FortyData.ebtw_eq (h4 : I.d {u} = 4) {B : Finset V} (huB : u ∉ B) (ha1 : a1 ∈ B) (hb1 : b1 ∈ B)
    (ha2 : a2 ∈ B) (hb2 : b2 ∈ B) : ebtw I.M {u} B = 4 := by sorry
