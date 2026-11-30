-- Prove2me | Theorems.hex_dd.hex_34.Thm_greenPot_eq_integral
-- name    : greenPot_eq_integral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T17:17:39.559755+00:00
-- url     : https://prove2.me/theorems/dd34b69f-9cfc-51bd-aabb-bdec3bb93e0b
-- title:
--   green Pot eq integral: green Pot eq integral
-- statement:
--   The Green potential as an integral against the Green function.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L6289-L6294
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L6289-L6294

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate
variable {F : ℂ → ℝ} {M ρ : ℝ}

theorem greenPot_eq_integral (hf : BddSupp F M ρ) (w : ℂ) :
    greenPot F w = ∫ η, diskGreen w η * F η := by sorry
