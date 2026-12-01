-- Prove2me | Theorems.hex_eb.hex_4e.Thm_ThreeFlow_mem_cut_iff_crosses
-- name    : ThreeFlow.mem_cut_iff_crosses
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:03:11.5581+00:00
-- url     : https://prove2.me/theorems/eb4e22b4-3e56-5827-ad17-6203637d6a37
-- title:
--   Three Flow: mem cut iff crosses
-- statement:
--   The Three Flow construction uses the mem cut iff crosses property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowCut.lean#L42-L43
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowCut.lean#L42-L43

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

theorem ThreeFlow.mem_cut_iff_crosses {M : MG V E} {A : Finset V} {e : E} : e ∈ M.cut A ↔ Crosses M A e := by sorry
