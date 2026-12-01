-- Prove2me | Theorems.hex_e7.hex_ab.Thm_SixFlow_MG_bd_sum
-- name    : SixFlow.MG.bd_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T21:57:20.031692+00:00
-- url     : https://prove2.me/theorems/e7ab4cff-806a-5cc2-9e5b-b65d46344f8c
-- title:
--   MG: bd sum
-- statement:
--   The MG construction uses the bd sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/SixFlowMG.lean#L123-L129
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/SixFlowMG.lean#L123-L129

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

theorem SixFlow.MG.bd_sum {ι : Type*} (s : Finset ι) (f : ι → E → A) (v : V) :
    M.bd (fun e => ∑ i ∈ s, f i e) v = ∑ i ∈ s, M.bd (f i) v := by sorry
