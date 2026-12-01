-- Prove2me | Theorems.hex_ef.hex_2e.Thm_ThreeFlow_ebtw_empty
-- name    : ThreeFlow.ebtw_empty
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:37:23.497419+00:00
-- url     : https://prove2.me/theorems/ef2e01a5-75b8-5923-a0b9-63a99b72d539
-- title:
--   Three Flow: ebtw empty
-- statement:
--   The Three Flow construction uses the ebtw empty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowCount.lean#L60-L62
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowCount.lean#L60-L62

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

theorem ThreeFlow.ebtw_empty (M : MG V E) (X : Finset V) : ebtw M X ∅ = 0 := by sorry
