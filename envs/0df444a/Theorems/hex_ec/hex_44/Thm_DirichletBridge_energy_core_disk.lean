-- Prove2me | Theorems.hex_ec.hex_44.Thm_DirichletBridge_energy_core_disk
-- name    : DirichletBridge.energy_core_disk
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:08:25.783696+00:00
-- url     : https://prove2.me/theorems/ec4422fc-7ff0-524f-afae-89af3a6868b6
-- title:
--   Dirichlet Bridge: energy core disk
-- statement:
--   The Dirichlet Bridge construction uses the energy core disk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L5915-L5923
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L5915-L5923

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
open DirichletBridge
open MeasureTheory Set Metric Topology
open scoped InnerProductSpace

theorem DirichletBridge.energy_core_disk (u : SmoothCore unitDisk) :
    energy unitDisk (coreToH01 unitDisk u) =
      ∫ z in unitDisk, ‖fderiv ℝ (u : ℂ → ℝ) z‖ ^ 2 := by sorry
