-- Prove2me | Theorems.hex_ec.hex_7a.Thm_DirichletBridge_dirichletOperator_closed
-- name    : DirichletBridge.dirichletOperator_closed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:32:41.388133+00:00
-- url     : https://prove2.me/theorems/ec7aa0a1-0071-575e-ab6f-65476037f3f7
-- title:
--   Dirichlet Bridge: dirichlet Operator closed
-- statement:
--   The Dirichlet Bridge construction uses the dirichlet Operator closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L5674-L5678
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L5674-L5678

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
noncomputable section
open scoped Topology
noncomputable section
noncomputable section
open DirichletBridge
open scoped InnerProductSpace

theorem DirichletBridge.dirichletOperator_closed (Ω : Set ℂ) (hopen : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) : (dirichletOperator Ω hbdd).IsClosed := by sorry
