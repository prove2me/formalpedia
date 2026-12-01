-- Prove2me | Theorems.hex_de.hex_08.Thm_ThreeFlow_Inst_root_edges_le_two
-- name    : ThreeFlow.Inst.root_edges_le_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:31:28.946492+00:00
-- url     : https://prove2.me/theorems/de08fd4a-1199-5ae9-8ceb-bd80c70aeeea
-- title:
--   Inst: root edges le two
-- statement:
--   A `(4, 0)`-vertex has at most two edges to the root.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowForty.lean#L485-L511
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowForty.lean#L485-L511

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

theorem ThreeFlow.Inst.root_edges_le_two (hI : I.Good) (hW2 : 2 ≤ I.W.card) {u : V} (hu : u ∈ I.W)
    (h4 : I.d {u} = 4) (hβ : I.β u = 0) :
    ((I.M.cut {u}).filter fun e => other I.M u e = I.z).card ≤ 2 := by sorry
