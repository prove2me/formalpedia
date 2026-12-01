-- Prove2me | Theorems.hex_e8.hex_2c.Thm_ThreeFlow_cut_empty
-- name    : ThreeFlow.cut_empty
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:36:49.608297+00:00
-- url     : https://prove2.me/theorems/e82c9dd8-9966-55d2-ae21-da367826076c
-- title:
--   Three Flow: cut empty
-- statement:
--   The Three Flow construction uses the cut empty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowCount.lean#L31-L34
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowCount.lean#L31-L34

module
public import Definitions.hex_7c.hex_47.Def_ThreeFlowLib_ThreeFlowAbsorb
public import Definitions.hex_a3.hex_b7.Def_ThreeFlowLib_ThreeFlowCount
set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]

theorem ThreeFlow.cut_empty (M : MG V E) : (M.cut ∅).card = 0 := by sorry
