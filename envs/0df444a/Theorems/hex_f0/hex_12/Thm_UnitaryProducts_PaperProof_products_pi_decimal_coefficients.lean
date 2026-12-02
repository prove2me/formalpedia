-- Prove2me | Theorems.hex_f0.hex_12.Thm_UnitaryProducts_PaperProof_products_pi_decimal_coefficients
-- name    : UnitaryProducts.PaperProof.products_pi_decimal_coefficients
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:46:24.626427+00:00
-- url     : https://prove2.me/theorems/f012e528-0a6f-5e39-bdd4-e7dbb5ea8073
-- title:
--   Paper Proof: products pi decimal coefficients
-- statement:
--   The three decimal coefficients in Theorem A are upper bounds for the exact
--   width-pi endpoint, Lipschitz, and quadratic coefficients of (4.6).
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ExamplesPi.lean#L50-L70
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ExamplesPi.lean#L50-L70

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_bc.hex_3c.Def_UnitaryProducts_PaperProof_UniformConsequences
public import Definitions.hex_6a.hex_01.Def_UnitaryProducts_PaperProof_WalkCoefficients
public import Definitions.hex_83.hex_e4.Def_UnitaryProducts_PaperProof_ExamplesPi
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped Matrix.Norms.L2Operator
open Set Real
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Corrector
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.products_pi_decimal_coefficients :
    2 * (1 / (2 * π) - 1 / π ^ 2) < (116 / 1000 : ℝ) ∧
    1 / 24 + 1 / π ^ 2 < (143 / 1000 : ℝ) ∧
    5 / (8 * π) - 1 / (4 * π ^ 2) - 4 / π ^ 3 + 1 / 64 < (61 / 1000 : ℝ) := by sorry
