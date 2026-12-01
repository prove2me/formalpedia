-- Prove2me | Theorems.hex_ed.hex_45.Thm_ThreeFlow_ebtw_mono_right
-- name    : ThreeFlow.ebtw_mono_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:37:22.812398+00:00
-- url     : https://prove2.me/theorems/ed45ff7a-dd02-59ab-a1fd-07d2da518ee7
-- title:
--   Three Flow: ebtw mono right
-- statement:
--   The Three Flow construction uses the ebtw mono right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowCount.lean#L51-L58
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowCount.lean#L51-L58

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

theorem ThreeFlow.ebtw_mono_right (M : MG V E) (X : Finset V) {Y Y' : Finset V} (h : Y ⊆ Y') :
    ebtw M X Y ≤ ebtw M X Y' := by sorry
