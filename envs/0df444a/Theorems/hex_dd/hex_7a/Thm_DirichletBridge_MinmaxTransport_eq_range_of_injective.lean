-- Prove2me | Theorems.hex_dd.hex_7a.Thm_DirichletBridge_MinmaxTransport_eq_range_of_injective
-- name    : DirichletBridge.MinmaxTransport.eq_range_of_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:07:11.285067+00:00
-- url     : https://prove2.me/theorems/dd7ae693-4e0a-54e3-807c-bc3d34637664
-- title:
--   Minmax Transport: eq range of injective
-- statement:
--   The Minmax Transport construction uses the eq range of injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L5538-L5553
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L5538-L5553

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
open DirichletBridge DirichletBridge.MinmaxTransport
variable {U W : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W]

theorem DirichletBridge.MinmaxTransport.eq_range_of_injective (P : U →ₗ[ℝ] W) (hP : Function.Injective P)
    (R : U → ENNReal) (Q : W → ENNReal) (hR : ∀ u, Q (P u) = R u) (j : ℕ) :
    minmax P.range Q j = minmax ⊤ R j := by sorry
