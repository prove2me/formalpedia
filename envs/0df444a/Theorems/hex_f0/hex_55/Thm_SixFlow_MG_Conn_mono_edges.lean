-- Prove2me | Theorems.hex_f0.hex_55.Thm_SixFlow_MG_Conn_mono_edges
-- name    : SixFlow.MG.Conn.mono_edges
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T21:58:58.869025+00:00
-- url     : https://prove2.me/theorems/f0557e1e-f730-57f2-a1db-b386bae9c863
-- title:
--   Conn: mono edges
-- statement:
--   The Conn construction uses the mono edges property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/SixFlowMG.lean#L237-L239
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/SixFlowMG.lean#L237-L239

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

theorem SixFlow.MG.Conn.mono_edges {Q Q' : Finset E} {W : Finset V} (h : M.Conn Q W) (hQ : Q ⊆ Q')
    (hQ' : Q' ⊆ M.ins W) : M.Conn Q' W := by sorry
