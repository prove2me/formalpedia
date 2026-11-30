-- Prove2me | Theorems.hex_fe.hex_fb.Thm_DirichletTransform_isRegCarlsonContinuation_taylor_of_geometric_bound
-- name    : DirichletTransform.isRegCarlsonContinuation_taylor_of_geometric_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:52:50.49423+00:00
-- url     : https://prove2.me/theorems/fefbd851-d1db-4750-b371-4e5052d1e46d
-- title:
--   Dirichlet Transform: is Reg Carlson Continuation taylor of geometric bound
-- statement:
--   A geometric coefficient bound yields a continued Taylor average. This internal
--   criterion is discharged automatically by `isRegCarlsonContinuation_taylor`.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/TaylorContinuation.lean#L36-L66
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/TaylorContinuation.lean#L36-L66

module
public import Definitions.hex_29.hex_8e.Def_Carlson_RPolynomial_PowerSeries
public import Definitions.hex_e4.hex_a2.Def_Carlson_RPolynomial_SharpEstimates
public import Definitions.hex_83.hex_70.Def_Dirichlet_Average_Continuation
public import Definitions.hex_83.hex_8c.Def_SeveralComplexVariables_LocallyUniform
public import Mathlib.Analysis.Complex.TaylorSeries
public import Definitions.hex_a0.hex_2e.Def_Carlson_RPolynomial_TaylorContinuation
set_option autoImplicit true
@[expose] public section
open Complex Set
open scoped Classical Topology NNReal ENNReal
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.isRegCarlsonContinuation_taylor_of_geometric_bound
    (A : ℂ) (a : ℕ → ℂ) (z : ι → ℂ) (f : ℂ → ℂ)
    {C q : ℝ} (hC : 0 ≤ C) (hq : 0 ≤ q)
    (hqr : q * ‖fun i => z i - A‖ < 1) (ha : ∀ n, ‖a n‖ ≤ C * q ^ n)
    (hsum : ∀ u ∈ Convexity.StdSimplex.coordinateSet ℝ ι,
      HasSum (fun n => a n * (carlsonAffineForm z u - A) ^ n) (f (carlsonAffineForm z u))) :
    IsRegCarlsonContinuation f z (regCarlsonTaylorSeries A a z) := by sorry
