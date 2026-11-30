-- Prove2me | Theorems.hex_e3.hex_de.Thm_DirichletTransform_isRegCarlsonContinuation_taylor
-- name    : DirichletTransform.isRegCarlsonContinuation_taylor
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:52:09.485472+00:00
-- url     : https://prove2.me/theorems/e3dec1ea-e6c5-5522-b61b-ee915d6803ac
-- title:
--   Dirichlet Transform: is Reg Carlson Continuation taylor
-- statement:
--   Carlson's Theorem 6.3-1, entire in the parameters on the full holomorphy disk.
--   The coefficients are the usual scalar Taylor coefficients `f⁽ⁿ⁾(A) / n!`.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/TaylorContinuation.lean#L102-L115
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/TaylorContinuation.lean#L102-L115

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

theorem DirichletTransform.isRegCarlsonContinuation_taylor {A : ℂ} {R : ℝ}
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (Metric.ball A R))
    {z : ι → ℂ} (hz : ‖fun i => z i - A‖ < R) :
    IsRegCarlsonContinuation f z
      (regCarlsonTaylorSeries A (fun n => iteratedDeriv n f A / n.factorial) z) := by sorry
