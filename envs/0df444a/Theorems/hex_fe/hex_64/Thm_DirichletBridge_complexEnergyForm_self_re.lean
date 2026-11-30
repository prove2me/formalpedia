-- Prove2me | Theorems.hex_fe.hex_64.Thm_DirichletBridge_complexEnergyForm_self_re
-- name    : DirichletBridge.complexEnergyForm_self_re
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:11:57.526567+00:00
-- url     : https://prove2.me/theorems/fe643c20-4e91-5224-81fd-7b5e93819217
-- title:
--   Dirichlet Bridge: complex Energy Form self re
-- statement:
--   The Dirichlet Bridge construction uses the complex Energy Form self re property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L7631-L7639
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L7631-L7639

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
noncomputable section
set_option synthInstance.maxHeartbeats 200000
open DirichletBridge
open MeasureTheory Set Metric Topology
open scoped InnerProductSpace

theorem DirichletBridge.complexEnergyForm_self_re (Ω : Set ℂ) (hΩ : MeasurableSet Ω)
    (u : ComplexH01 Ω) :
    (complexEnergyForm Ω u u).re =
      energyForm Ω (realH01Part Ω hΩ u) (realH01Part Ω hΩ u) +
      energyForm Ω (imagH01Part Ω hΩ u) (imagH01Part Ω hΩ u) := by sorry
