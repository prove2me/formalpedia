-- Prove2me | Theorems.hex_de.hex_a6.Thm_UnitaryProducts_evalCLM_apply
-- name    : UnitaryProducts.evalCLM_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:02:55.958125+00:00
-- url     : https://prove2.me/theorems/dea6b982-3db4-56fe-a900-46303c60d9e5
-- title:
--   Unitary Products: eval CLM apply
-- statement:
--   `evalCLM v X` is $Xv$.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/Simulation.lean#L232-L233
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/Simulation.lean#L232-L233

module
public import Mathlib
public import Definitions.hex_73.hex_71.Def_UnitaryProducts_Evolution_Simulation
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open Complex Set MeasureTheory NormedSpace
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.evalCLM_apply (v : EuclideanSpace ℂ (Fin d)) (X : 𝕄) :
    evalCLM v X = Matrix.toEuclideanCLM (𝕜 := ℂ) X v := by sorry
