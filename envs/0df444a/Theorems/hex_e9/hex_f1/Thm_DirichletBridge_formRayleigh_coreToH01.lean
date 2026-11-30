-- Prove2me | Theorems.hex_e9.hex_f1.Thm_DirichletBridge_formRayleigh_coreToH01
-- name    : DirichletBridge.formRayleigh_coreToH01
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:07:15.269969+00:00
-- url     : https://prove2.me/theorems/e9f1e217-cf14-576f-a612-ba3c0f5043f6
-- title:
--   Dirichlet Bridge: form Rayleigh core To H01
-- statement:
--   On the smooth core the actual gradient form has exactly the original
--   Rayleigh quotient, with no added L² term and no change of normalization.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L5582-L5588
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L5582-L5588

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
open DirichletBridge
open MeasureTheory Set
open scoped InnerProductSpace

theorem DirichletBridge.formRayleigh_coreToH01 (Ω : Set ℂ) (u : SmoothCore Ω) :
    PolyaBridge.CoreMinmax.formRayleigh (energyForm Ω) (value Ω) (coreToH01 Ω u) =
      rayleigh (u : ℂ → ℝ) := by sorry
