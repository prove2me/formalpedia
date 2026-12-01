-- Prove2me | Theorems.hex_dc.hex_0b.Thm_SixFlow_MG_Conn_singleton_empty
-- name    : SixFlow.MG.Conn.singleton_empty
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T21:57:50.790661+00:00
-- url     : https://prove2.me/theorems/dc0b6bf1-3d79-5a5d-ab85-a0c29d434d4d
-- title:
--   Conn: singleton empty
-- statement:
--   The Conn construction uses the singleton empty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/SixFlowMG.lean#L267-L270
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/SixFlowMG.lean#L267-L270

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

theorem SixFlow.MG.Conn.singleton_empty (x : V) : M.Conn (∅ : Finset E) {x} := by sorry
