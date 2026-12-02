-- Prove2me | Theorems.hex_e8.hex_93.Thm_UnitaryProducts_Corrector_centerCoeff_power_eq_difference
-- name    : UnitaryProducts.Corrector.centerCoeff_power_eq_difference
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:08:13.022145+00:00
-- url     : https://prove2.me/theorems/e8934774-4b3d-5287-9380-56528e4771f4
-- title:
--   Corrector: center Coeff power eq difference
-- statement:
--   Summing the center coefficients separates the full cotangent series and its half argument.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/PartialFractions.lean#L291-L302
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/PartialFractions.lean#L291-L302

module
public import Mathlib
public import Definitions.hex_e1.hex_1c.Def_UnitaryProducts_Corrector_PartialFractions
set_option autoImplicit true
@[expose] public section
public section
open Real
open scoped BigOperators
noncomputable section
open UnitaryProducts UnitaryProducts.Corrector

theorem UnitaryProducts.Corrector.centerCoeff_power_eq_difference {x : ℝ} (hx : |x| < 2 * π) :
    (∑' n : ℕ, centerCoeff n * x ^ n) =
      (∑' n : ℕ, frameCoeff n * x ^ n) - (∑' n : ℕ, frameCoeff n * (x / 2) ^ n) / 2 := by sorry
