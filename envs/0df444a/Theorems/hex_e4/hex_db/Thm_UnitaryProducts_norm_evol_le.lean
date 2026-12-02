-- Prove2me | Theorems.hex_e4.hex_db.Thm_UnitaryProducts_norm_evol_le
-- name    : UnitaryProducts.norm_evol_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:05:54.790661+00:00
-- url     : https://prove2.me/theorems/e4db46d4-5436-5155-a078-2be24320f120
-- title:
--   Unitary Products: norm evol le
-- statement:
--   $\|e^{-iuG}\| \le 1$ for Hermitian $G$.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/Simulation.lean#L432-L433
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/Simulation.lean#L432-L433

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

theorem UnitaryProducts.norm_evol_le {G : 𝕄} (hG : G.IsHermitian) (u : ℝ) : ‖evol G u‖ ≤ 1 := by sorry
