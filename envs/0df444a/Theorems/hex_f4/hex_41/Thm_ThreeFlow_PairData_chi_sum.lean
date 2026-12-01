-- Prove2me | Theorems.hex_f4.hex_41.Thm_ThreeFlow_PairData_chi_sum
-- name    : ThreeFlow.PairData.chi_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:22:49.962624+00:00
-- url     : https://prove2.me/theorems/f441d589-9080-5080-8d16-7d0d6f870bd9
-- title:
--   Pair Data: chi sum
-- statement:
--   The Pair Data construction uses the chi sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowLift.lean#L127-L131
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowLift.lean#L127-L131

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
variable {M : MG V E} {u a b : V} {p q : E}

theorem ThreeFlow.PairData.chi_sum (h : PairData M u p q a b) {A : Finset V} (huA : u ∉ A) :
    chi M A p + chi M A q = (if a ∈ A then 1 else 0) + (if b ∈ A then 1 else 0) := by sorry
