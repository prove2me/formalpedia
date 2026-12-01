-- Prove2me | Theorems.hex_ec.hex_7b.Thm_ThreeFlow_Inst_solvable_of_move
-- name    : ThreeFlow.Inst.solvable_of_move
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:19:46.73948+00:00
-- url     : https://prove2.me/theorems/ec7b6621-9b46-5448-a217-f30a24ab153f
-- title:
--   Inst: solvable of move
-- statement:
--   **Reduction: moving an edge end to a deficient root.**
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowMove.lean#L316-L341
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowMove.lean#L316-L341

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

theorem ThreeFlow.Inst.solvable_of_move {I : Inst V E} (ih : I.IH) (hI : I.Good) (hR : I.NoTight)
    (hdef : Deficient (I.d {I.z}) (I.β I.z)) {e : E} {u v : V} (h : EdgeUV I e u v)
    (hu : u ∈ I.W) (h40 : ¬ (I.d {u} = 4 ∧ I.β u = 0)) : I.Solvable := by sorry
