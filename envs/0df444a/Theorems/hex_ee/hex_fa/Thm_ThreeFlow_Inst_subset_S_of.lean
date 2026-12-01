-- Prove2me | Theorems.hex_ee.hex_fa.Thm_ThreeFlow_Inst_subset_S_of
-- name    : ThreeFlow.Inst.subset_S_of
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:15:52.259222+00:00
-- url     : https://prove2.me/theorems/eefad485-8927-5860-874a-8109619e4953
-- title:
--   Inst: subset S of
-- statement:
--   The Inst construction uses the subset S of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowTight.lean#L51-L51
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowTight.lean#L51-L51

module
public import Definitions.hex_41.hex_1e.Def_ThreeFlowLib_ThreeFlowSplit
public import Definitions.hex_81.hex_90.Def_ThreeFlowLib_ThreeFlowTight
set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
open ThreeFlow.Inst
variable {I : Inst V E} {A : Finset V} {g : E → ZMod 3}

theorem ThreeFlow.Inst.subset_S_of (hAW : A ⊆ I.W) : A ⊆ I.S := by sorry
