-- Prove2me | Theorems.hex_ec.hex_52.Thm_UnitaryProducts_Paper_UnitStepsProse_pow_sub_pow_sum
-- name    : UnitaryProducts.Paper.UnitStepsProse.pow_sub_pow_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:03:47.912165+00:00
-- url     : https://prove2.me/theorems/ec521e94-d8ad-58a4-8b87-772a40dbd12e
-- title:
--   Unit Steps Prose: pow sub pow sum
-- statement:
--   Section 4, power-series argument: the exact noncommutative telescoping identity.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/Simulation.lean#L64-L77
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/Simulation.lean#L64-L77

module
public import Mathlib
public import Definitions.hex_73.hex_71.Def_UnitaryProducts_Evolution_Simulation
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse

theorem UnitaryProducts.Paper.UnitStepsProse.pow_sub_pow_sum {A : Type*} [Ring A] (a b : A) (n : ℕ) :
    a ^ n - b ^ n = ∑ k ∈ Finset.range n, a ^ k * (a - b) * b ^ (n - 1 - k) := by sorry
