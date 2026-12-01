-- Prove2me | Theorems.hex_fd.hex_9a.Thm_SixFlow_MG_bd_neg
-- name    : SixFlow.MG.bd_neg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T21:57:01.869714+00:00
-- url     : https://prove2.me/theorems/fd9a4ac4-280d-5aca-a2f6-aee18b440292
-- title:
--   MG: bd neg
-- statement:
--   The MG construction uses the bd neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/SixFlowMG.lean#L107-L111
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/SixFlowMG.lean#L107-L111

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

theorem SixFlow.MG.bd_neg (f : E → A) : M.bd (-f) = -M.bd f := by sorry
