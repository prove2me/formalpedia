-- Prove2me | Theorems.hex_dc.hex_3b.Thm_DirichletTransform_carlsonAffineForm_confluentVariables
-- name    : DirichletTransform.carlsonAffineForm_confluentVariables
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:17:28.051509+00:00
-- url     : https://prove2.me/theorems/dc3b17fa-7ccc-5ad8-b3dd-546d8aa69de2
-- title:
--   Dirichlet Transform: carlson Affine Form confluent Variables
-- statement:
--   Carlson's affine form turns confluent variables into the corresponding scalar confluent
--   variable.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Confluence.lean#L40-L50
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Confluence.lean#L40-L50

module
public import Definitions.hex_9b.hex_60.Def_Carlson_R_Integral
public import Definitions.hex_3e.hex_4b.Def_Carlson_S
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Definitions.hex_01.hex_2b.Def_Carlson_R_Confluence
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory MeasureTheory.Measure ProbabilityTheory Filter
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.carlsonAffineForm_confluentVariables {u : ι → ℝ}
    (hu : u ∈ Convexity.StdSimplex.coordinateSet ℝ ι) (n : ℕ) (z : ι → ℂ) :
    carlsonAffineForm (carlsonConfluentVariables n z) u =
      1 + carlsonAffineForm z u / n := by sorry
