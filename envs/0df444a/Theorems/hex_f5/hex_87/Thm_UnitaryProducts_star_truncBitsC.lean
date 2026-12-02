-- Prove2me | Theorems.hex_f5.hex_87.Thm_UnitaryProducts_star_truncBitsC
-- name    : UnitaryProducts.star_truncBitsC
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:04:24.780874+00:00
-- url     : https://prove2.me/theorems/f5871c96-333d-512d-b2cf-595b50e894ce
-- title:
--   Unitary Products: star trunc Bits C
-- statement:
--   Truncation commutes with complex conjugation.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/Simulation.lean#L514-L515
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/Simulation.lean#L514-L515

module
public import Mathlib
public import Definitions.hex_73.hex_71.Def_UnitaryProducts_Evolution_Simulation
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open NormedSpace Complex Set Finset
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.star_truncBitsC (k : ℕ) (z : ℂ) : star (truncBitsC k z) = truncBitsC k (star z) := by sorry
