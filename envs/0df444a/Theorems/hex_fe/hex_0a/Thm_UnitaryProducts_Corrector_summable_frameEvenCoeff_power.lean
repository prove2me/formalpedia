-- Prove2me | Theorems.hex_fe.hex_0a.Thm_UnitaryProducts_Corrector_summable_frameEvenCoeff_power
-- name    : UnitaryProducts.Corrector.summable_frameEvenCoeff_power
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:02:54.173859+00:00
-- url     : https://prove2.me/theorems/fe0a6e9d-d565-5b28-8a29-a62d2da22c77
-- title:
--   Corrector: summable frame Even Coeff power
-- statement:
--   The even Taylor series converges throughout the open disc of radius `2π`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/PartialFractions.lean#L90-L108
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/PartialFractions.lean#L90-L108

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

theorem UnitaryProducts.Corrector.summable_frameEvenCoeff_power {x : ℝ} (hx : |x| < 2 * π) :
    Summable (fun k : ℕ ↦ frameEvenCoeff k * x ^ (2 * k)) := by sorry
