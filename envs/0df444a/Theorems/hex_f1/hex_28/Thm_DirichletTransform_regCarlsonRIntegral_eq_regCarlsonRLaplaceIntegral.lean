-- Prove2me | Theorems.hex_f1.hex_28.Thm_DirichletTransform_regCarlsonRIntegral_eq_regCarlsonRLaplaceIntegral
-- name    : DirichletTransform.regCarlsonRIntegral_eq_regCarlsonRLaplaceIntegral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:08:42.841351+00:00
-- url     : https://prove2.me/theorems/f1284932-7448-5cdf-aee6-aba287f9a320
-- title:
--   Dirichlet Transform: reg Carlson RIntegral eq reg Carlson RLaplace Integral
-- statement:
--   Carlson's inverse confluence formula, Theorem 5.10-2, in regularized form.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Laplace.lean#L269-L452
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Laplace.lean#L269-L452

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

theorem DirichletTransform.regCarlsonRIntegral_eq_regCarlsonRLaplaceIntegral
    {a : ℂ} (ha : 0 < a.re) {b z : ι → ℂ}
    (hb : b ∈ mvBetaConvergent) (hz : z ∈ carlsonRVariableDomain) :
    regCarlsonRIntegral (-a) b z = regCarlsonRLaplaceIntegral a b z := by sorry
