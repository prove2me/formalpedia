-- Prove2me | Theorems.hex_f7.hex_d3.Thm_DirichletBridge_energyForm_eq_domainGradient
-- name    : DirichletBridge.energyForm_eq_domainGradient
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:07:12.110108+00:00
-- url     : https://prove2.me/theorems/f7d38cd6-38cc-5e70-b52f-13f2b55edcf5
-- title:
--   Dirichlet Bridge: energy Form eq domain Gradient
-- statement:
--   The Dirichlet Bridge construction uses the energy Form eq domain Gradient property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L4449-L4459
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L4449-L4459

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

theorem DirichletBridge.energyForm_eq_domainGradient (Ω : Set ℂ) (hΩ : MeasurableSet Ω)
    (u v : H01 Ω) :
    energyForm Ω u v = ⟪domainGradient Ω 0 u, domainGradient Ω 0 v⟫_ℝ +
      ⟪domainGradient Ω 1 u, domainGradient Ω 1 v⟫_ℝ := by sorry
