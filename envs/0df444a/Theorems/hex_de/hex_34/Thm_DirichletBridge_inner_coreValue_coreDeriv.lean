-- Prove2me | Theorems.hex_de.hex_34.Thm_DirichletBridge_inner_coreValue_coreDeriv
-- name    : DirichletBridge.inner_coreValue_coreDeriv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:54:57.412141+00:00
-- url     : https://prove2.me/theorems/de3498d2-88ce-5ba1-aeec-0a3944c2af56
-- title:
--   Dirichlet Bridge: inner core Value core Deriv
-- statement:
--   The Dirichlet Bridge construction uses the inner core Value core Deriv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L4040-L4049
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L4040-L4049

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
open DirichletBridge
open MeasureTheory Set Topology
open scoped InnerProductSpace

theorem DirichletBridge.inner_coreValue_coreDeriv (Ω Δ : Set ℂ) (u : SmoothCore Ω)
    (w : SmoothCore Δ) (v : ℂ) :
    ⟪coreValue Ω u, coreDeriv Δ v w⟫_ℝ =
      ∫ z, (u : ℂ → ℝ) z * fderiv ℝ (w : ℂ → ℝ) z v := by sorry
