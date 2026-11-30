-- Prove2me | Theorems.hex_f2.hex_13.Thm_DirichletTransform_integral_carlsonLaplaceKernel
-- name    : DirichletTransform.integral_carlsonLaplaceKernel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:08:16.246056+00:00
-- url     : https://prove2.me/theorems/f213631f-870d-5f15-bd38-d5a74d3aa42b
-- title:
--   Dirichlet Transform: integral carlson Laplace Kernel
-- statement:
--   The complex-rate Gamma integral needed in Carlson's inverse confluence theorem.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Laplace.lean#L210-L266
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Laplace.lean#L210-L266

module
public import Definitions.hex_90.hex_43.Def_Carlson_R_Basic
public import Definitions.hex_3e.hex_4b.Def_Carlson_S
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Convex.PathConnected
public import Definitions.hex_83.hex_9b.Def_Carlson_R_Laplace
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Set Filter
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.integral_carlsonLaplaceKernel {a w : ℂ}
    (ha : 0 < a.re) (hw : 0 < w.re) :
    ∫ y : ℝ in Set.Ioi (0 : ℝ), (y : ℂ) ^ (a - 1) * exp (-(y : ℂ) * w) =
      w ^ (-a) * Gamma a := by sorry
