-- Prove2me | Theorems.hex_ee.hex_92.Thm_DirichletTransform_powerPartitionDenom_ne_zero
-- name    : DirichletTransform.powerPartitionDenom_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:59:01.445623+00:00
-- url     : https://prove2.me/theorems/ee927359-889c-5aeb-bfb5-0cb778e160c9
-- title:
--   Dirichlet Transform: power Partition Denom ne zero
-- statement:
--   The Dirichlet Transform construction uses the power Partition Denom ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Smooth.lean#L241-L256
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Smooth.lean#L241-L256

module
public import Definitions.hex_72.hex_19.Def_StdSimplexMeasure_CoordinateRealization
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Definitions.hex_c8.hex_6e.Def_StdSimplexMeasure_Smooth
set_option autoImplicit true
@[expose] public section
open Complex Set Filter
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.powerPartitionDenom_ne_zero (M : ℕ) {u : ι → ℝ}
    (hu : u ∈ Convexity.StdSimplex.coordinateSet ℝ ι) : powerPartitionDenom M u ≠ 0 := by sorry
