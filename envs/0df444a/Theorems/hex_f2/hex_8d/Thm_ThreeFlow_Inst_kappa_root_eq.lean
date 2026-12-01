-- Prove2me | Theorems.hex_f2.hex_8d.Thm_ThreeFlow_Inst_kappa_root_eq
-- name    : ThreeFlow.Inst.kappa_root_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:08:16.606651+00:00
-- url     : https://prove2.me/theorems/f28d2596-1a0e-5f39-8d5b-f76f27f11589
-- title:
--   Inst: kappa root eq
-- statement:
--   The Inst construction uses the kappa root eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowDelete.lean#L207-L211
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowDelete.lean#L207-L211

module
public import Definitions.hex_5d.hex_70.Def_ThreeFlowLib_ThreeFlowCut
public import Definitions.hex_f9.hex_c9.Def_ThreeFlowLib_ThreeFlowDelete
set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
open ThreeFlow.Inst

theorem ThreeFlow.Inst.kappa_root_eq {I : Inst V E} {e : E} {s : ZMod 3} (hsD : e ∈ I.M.cut {I.z} → s = I.D e) :
    kappa I.M I.D I.z e = kappa I.M (fun _ => s) I.z e := by sorry
