-- Prove2me | Theorems.hex_eb.hex_a8.Thm_ThreeFlow_Inst_six_misses_le_one
-- name    : ThreeFlow.Inst.six_misses_le_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:39:02.555788+00:00
-- url     : https://prove2.me/theorems/eba82374-137e-5671-a7a0-70eb10c70d06
-- title:
--   Inst: six misses le one
-- statement:
--   A set containing `x` with `d = 6` and boundary `0` misses at most one neighbour of `x`.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowSix.lean#L93-L145
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowSix.lean#L93-L145

module
public import Definitions.hex_a3.hex_b7.Def_ThreeFlowLib_ThreeFlowCount
public import Definitions.hex_54.hex_1a.Def_ThreeFlowLib_ThreeFlowSix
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
variable (hI : I.Good) (hR : I.NoTight) (hdig : I.NoDigon) {x : V} (hx : x ∈ I.W)
  (hdx : I.d {x} = 6) (hβx : I.β x = -1) (hN : (wEdges I x).card = 5)
include hI hR hdig hx hdx hβx hN

theorem ThreeFlow.Inst.six_misses_le_one {A : Finset V} (hAW : A ⊆ I.W) (hxA : x ∈ A) (h2 : 2 ≤ A.card)
    (hAne : A ≠ I.W) (hd : I.d A = 6) (hb : I.bs A = 0) :
    ((wEdges I x).filter fun e => other I.M x e ∉ A).card ≤ 1 := by sorry
