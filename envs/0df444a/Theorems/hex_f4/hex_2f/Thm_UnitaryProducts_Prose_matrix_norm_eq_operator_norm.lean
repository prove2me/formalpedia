-- Prove2me | Theorems.hex_f4.hex_2f.Thm_UnitaryProducts_Prose_matrix_norm_eq_operator_norm
-- name    : UnitaryProducts.Prose.matrix_norm_eq_operator_norm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:02:15.118951+00:00
-- url     : https://prove2.me/theorems/f42fbbad-8d21-54fe-a521-c08796f28cb1
-- title:
--   Prose: matrix norm eq operator norm
-- statement:
--   Section 2, opening norm convention: the matrix norm used in every statement
--   is the operator norm of its action on Euclidean space.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/FinalSteps.lean#L30-L32
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/FinalSteps.lean#L30-L32

module
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_39.hex_4c.Def_UnitaryProducts_Prose_Preliminaries
public import Definitions.hex_17.hex_36.Def_UnitaryProducts_Prose_FinalSteps
set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter MeasureTheory
open UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.Prose

theorem UnitaryProducts.Prose.matrix_norm_eq_operator_norm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    ‖A‖ = ‖(Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)) A‖ := by sorry
