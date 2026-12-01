-- Prove2me | Theorems.hex_e1.hex_6e.Thm_ThreeFlow_Inst_z_mem_compl
-- name    : ThreeFlow.Inst.z_mem_compl
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:15:52.539318+00:00
-- url     : https://prove2.me/theorems/e16e1287-775e-5276-bc74-1fe67478aa50
-- title:
--   Inst: z mem compl
-- statement:
--   The Inst construction uses the z mem compl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowTight.lean#L44-L45
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowTight.lean#L44-L45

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

theorem ThreeFlow.Inst.z_mem_compl (hI : I.Pre) (hAW : A ⊆ I.W) : I.z ∈ I.S \ A := by sorry
