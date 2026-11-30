-- Prove2me | Theorems.hex_e5.hex_1a.Thm_DirichletTransform_norm_le_of_mem_carlsonSmallVariableSector
-- name    : DirichletTransform.norm_le_of_mem_carlsonSmallVariableSector
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:29:56.076127+00:00
-- url     : https://prove2.me/theorems/e51ad57e-f38b-57ae-8cb6-af1dce2c3c3a
-- title:
--   Dirichlet Transform: norm le of mem carlson Small Variable Sector
-- statement:
--   Every point of Carlson's small-variable sector has norm at most its radius.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SmallVariable.lean#L37-L39
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SmallVariable.lean#L37-L39

module
public import Definitions.hex_8b.hex_39.Def_Carlson_R_IntegralEvaluation
public import Definitions.hex_0d.hex_03.Def_Carlson_R_Relations
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Definitions.hex_fa.hex_02.Def_Carlson_R_SmallVariable
set_option autoImplicit true
@[expose] public section
open Complex Filter ProbabilityTheory MeasureTheory
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.norm_le_of_mem_carlsonSmallVariableSector {δ r : ℝ} {w : ℂ}
    (hw : w ∈ carlsonSmallVariableSector δ r) : ‖w‖ ≤ r := by sorry
