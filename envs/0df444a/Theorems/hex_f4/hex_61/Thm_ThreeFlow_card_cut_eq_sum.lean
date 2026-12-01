-- Prove2me | Theorems.hex_f4.hex_61.Thm_ThreeFlow_card_cut_eq_sum
-- name    : ThreeFlow.card_cut_eq_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:03:13.111273+00:00
-- url     : https://prove2.me/theorems/f461ca97-34de-52b3-a72e-3a068b68d19d
-- title:
--   Three Flow: card cut eq sum
-- statement:
--   The Three Flow construction uses the card cut eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowCut.lean#L117-L120
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowCut.lean#L117-L120

module
public import Definitions.hex_cb.hex_e2.Def_ThreeFlowLib_ThreeFlowInst
public import Definitions.hex_5d.hex_70.Def_ThreeFlowLib_ThreeFlowCut
set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]

theorem ThreeFlow.card_cut_eq_sum (M : MG V E) (A : Finset V) :
    (M.cut A).card = ∑ e ∈ M.act,
      if (M.src e ∈ A ∧ M.tgt e ∉ A) ∨ (M.src e ∉ A ∧ M.tgt e ∈ A) then 1 else 0 := by sorry
