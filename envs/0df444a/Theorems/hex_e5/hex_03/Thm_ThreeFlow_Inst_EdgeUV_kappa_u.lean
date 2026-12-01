-- Prove2me | Theorems.hex_e5.hex_03.Thm_ThreeFlow_Inst_EdgeUV_kappa_u
-- name    : ThreeFlow.Inst.EdgeUV.kappa_u
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:19:31.366587+00:00
-- url     : https://prove2.me/theorems/e50333a7-ad43-5074-af3b-526de62fd35e
-- title:
--   Edge UV: kappa u
-- statement:
--   The Edge UV construction uses the kappa u property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowMove.lean#L108-L112
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowMove.lean#L108-L112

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

theorem ThreeFlow.Inst.EdgeUV.kappa_u (h : EdgeUV I e u v) (g : E → ZMod 3) :
    kappa (moveEnd I.M e u I.z) g u e = 0 := by sorry
