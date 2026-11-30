-- Prove2me | Theorems.hex_f4.hex_58.Thm_DirichletTransform_ContDiffNearStdSimplex_continuousOn
-- name    : DirichletTransform.ContDiffNearStdSimplex.continuousOn
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:56:19.772176+00:00
-- url     : https://prove2.me/theorems/f458a4cd-5481-48d8-aed5-bb586d4c768b
-- title:
--   Cont Diff Near Std Simplex: continuous On
-- statement:
--   Finite differentiability on a neighborhood implies continuity on the closed simplex.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Smooth.lean#L46-L49
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Smooth.lean#L46-L49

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

theorem DirichletTransform.ContDiffNearStdSimplex.continuousOn {N : ℕ} {f : (ι → ℝ) → ℂ}
    (hf : ContDiffNearStdSimplex N f) : ContinuousOn f (Convexity.StdSimplex.coordinateSet ℝ ι) := by sorry
