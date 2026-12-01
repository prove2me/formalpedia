-- Prove2me | Theorems.hex_e6.hex_e1.Thm_SixFlow_MG_mem_of_reachable
-- name    : SixFlow.MG.mem_of_reachable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T21:57:36.014552+00:00
-- url     : https://prove2.me/theorems/e6e17f99-5bb8-5906-af60-91fde2eeadb2
-- title:
--   MG: mem of reachable
-- statement:
--   The MG construction uses the mem of reachable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/SixFlowMG.lean#L211-L223
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/SixFlowMG.lean#L211-L223

module
public import Mathlib
public import Definitions.hex_86.hex_00.Def_ThreeFlowLib_SixFlowMG
set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
attribute [local instance low] Classical.propDecidable
open SixFlow
open SixFlow.MG
variable {V E : Type*} [Fintype V] {A : Type*} [AddCommGroup A] (M : MG V E)
variable {M}

theorem SixFlow.MG.mem_of_reachable {Q : Finset E} {T : Finset V} (hQ : Q ⊆ M.ins T) {a b : V}
    (ha : a ∈ T) (h : (M.shadow Q).Reachable a b) : b ∈ T := by sorry
