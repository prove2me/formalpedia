-- Prove2me | Theorems.hex_e9.hex_c9.Thm_UnitaryProducts_Corrector_frameCoeff_power_eq_partialFractions
-- name    : UnitaryProducts.Corrector.frameCoeff_power_eq_partialFractions
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:05:03.412896+00:00
-- url     : https://prove2.me/theorems/e9c9eb4c-c2ce-5d8c-85c5-40e145043d82
-- title:
--   Corrector: frame Coeff power eq partial Fractions
-- statement:
--   The Taylor series of the cotangent partial fractions.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/PartialFractions.lean#L152-L161
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/PartialFractions.lean#L152-L161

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
set_option maxHeartbeats 800000

theorem UnitaryProducts.Corrector.frameCoeff_power_eq_partialFractions {x : ℝ} (hx : |x| < 2 * π) :
    (∑' n : ℕ, frameCoeff n * x ^ n) =
      ∑' m : ℕ, 2 / ((2 * π * (m + 1 : ℝ)) ^ 2 - x ^ 2) := by sorry
