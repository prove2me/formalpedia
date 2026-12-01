-- Prove2me | Theorems.hex_fb.hex_83.Thm_SixFlow_MG_mem_cut
-- name    : SixFlow.MG.mem_cut
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T21:58:01.376396+00:00
-- url     : https://prove2.me/theorems/fb8310f0-fdd7-5b24-a5c4-9317dd56b578
-- title:
--   MG: mem cut
-- statement:
--   The MG construction uses the mem cut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/SixFlowMG.lean#L79-L81
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/SixFlowMG.lean#L79-L81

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

theorem SixFlow.MG.mem_cut {S : Finset V} {e : E} :
    e ∈ M.cut S ↔ e ∈ M.act ∧ ((M.src e ∈ S ∧ M.tgt e ∉ S) ∨ (M.src e ∉ S ∧ M.tgt e ∈ S)) := by sorry
