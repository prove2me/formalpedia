-- Prove2me | Theorems.hex_e7.hex_3e.Thm_DirichletTransform_carlsonAffineForm_mem_convexHull
-- name    : DirichletTransform.carlsonAffineForm_mem_convexHull
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:56:52.303708+00:00
-- url     : https://prove2.me/theorems/e73e7b0f-b846-59aa-96d1-98b257cbb104
-- title:
--   Dirichlet Transform: carlson Affine Form mem convex Hull
-- statement:
--   Carlson's affine form lies in the real convex hull of its parameters.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Kernel.lean#L113-L119
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Kernel.lean#L113-L119

module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Definitions.hex_b5.hex_0e.Def_StdSimplexMeasure_Intrinsic
public import Mathlib.Analysis.Convex.Combination
public import Definitions.hex_f5.hex_a4.Def_Dirichlet_Average_Kernel
set_option autoImplicit true
@[expose] public section
open Complex
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.carlsonAffineForm_mem_convexHull (z : ι → ℂ) {u : ι → ℝ}
    (hu : u ∈ Convexity.StdSimplex.coordinateSet ℝ ι) :
    carlsonAffineForm z u ∈ convexHull ℝ (Set.range z) := by sorry
