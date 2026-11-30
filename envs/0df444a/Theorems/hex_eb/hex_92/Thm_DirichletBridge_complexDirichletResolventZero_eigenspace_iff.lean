-- Prove2me | Theorems.hex_eb.hex_92.Thm_DirichletBridge_complexDirichletResolventZero_eigenspace_iff
-- name    : DirichletBridge.complexDirichletResolventZero_eigenspace_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:10:50.336255+00:00
-- url     : https://prove2.me/theorems/eb923bdb-075c-51ce-acb5-e66679b9ea72
-- title:
--   Dirichlet Bridge: complex Dirichlet Resolvent Zero eigenspace iff
-- statement:
--   The Dirichlet Bridge construction uses the complex Dirichlet Resolvent Zero eigenspace iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L7193-L7198
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L7193-L7198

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
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
open DirichletBridge
open MeasureTheory Set Metric Topology
open scoped InnerProductSpace

theorem DirichletBridge.complexDirichletResolventZero_eigenspace_iff (Ω : Set ℂ)
    (hbdd : Bornology.IsBounded Ω) (μ : ℝ) (f : ComplexDomainL2 Ω) :
    f ∈ Module.End.eigenspace (complexDirichletResolventZero Ω hbdd).toLinearMap (μ : ℂ) ↔
      reL2 Ω f ∈ Module.End.eigenspace (dirichletResolventZero Ω hbdd).toLinearMap μ ∧
      imL2 Ω f ∈ Module.End.eigenspace (dirichletResolventZero Ω hbdd).toLinearMap μ := by sorry
