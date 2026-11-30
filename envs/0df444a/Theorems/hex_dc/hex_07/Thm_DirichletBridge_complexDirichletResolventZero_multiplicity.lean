-- Prove2me | Theorems.hex_dc.hex_07.Thm_DirichletBridge_complexDirichletResolventZero_multiplicity
-- name    : DirichletBridge.complexDirichletResolventZero_multiplicity
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:10:53.817845+00:00
-- url     : https://prove2.me/theorems/dc0710ce-bd0d-5645-9de2-a4f7254e62b5
-- title:
--   Dirichlet Bridge: complex Dirichlet Resolvent Zero multiplicity
-- statement:
--   The Dirichlet Bridge construction uses the complex Dirichlet Resolvent Zero multiplicity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L7223-L7229
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L7223-L7229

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

theorem DirichletBridge.complexDirichletResolventZero_multiplicity (Ω : Set ℂ) (hopen : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) (μ : ℝ) (hμ : μ ≠ 0) :
    Module.finrank ℂ
        (Module.End.eigenspace (complexDirichletResolventZero Ω hbdd).toLinearMap (μ : ℂ)) =
      Module.finrank ℝ (Module.End.eigenspace (dirichletResolventZero Ω hbdd).toLinearMap μ) := by sorry
