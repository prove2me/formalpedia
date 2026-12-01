-- Prove2me | Theorems.hex_ec.hex_d0.Thm_ThreeFlow_Inst_EdgeUV_kappa_z_orig
-- name    : ThreeFlow.Inst.EdgeUV.kappa_z_orig
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:19:06.343219+00:00
-- url     : https://prove2.me/theorems/ecd04077-1ec3-54c2-925e-f3b25a3c2a7e
-- title:
--   Edge UV: kappa z orig
-- statement:
--   The Edge UV construction uses the kappa z orig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowMove.lean#L114-L116
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowMove.lean#L114-L116

module
public import Definitions.hex_81.hex_90.Def_ThreeFlowLib_ThreeFlowTight
public import Definitions.hex_a5.hex_5c.Def_ThreeFlowLib_ThreeFlowMove
set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
open ThreeFlow.Inst
variable {I : Inst V E} {e : E} {u v : V} {s : ZMod 3}

theorem ThreeFlow.Inst.EdgeUV.kappa_z_orig (h : EdgeUV I e u v) (g : E → ZMod 3) : kappa I.M g I.z e = 0 := by sorry
