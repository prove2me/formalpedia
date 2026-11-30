-- Prove2me | Theorems.hex_f0.hex_08.Thm_DirichletTransform_carlsonRIntegral_eq_Gamma_mul_reg
-- name    : DirichletTransform.carlsonRIntegral_eq_Gamma_mul_reg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:56:19.633394+00:00
-- url     : https://prove2.me/theorems/f008507e-6446-577a-9e60-4477a5e393f6
-- title:
--   Dirichlet Transform: carlson RIntegral eq Gamma mul reg
-- statement:
--   The unregularized and regularized native integrals differ by `Γ(∑ i, b i)`.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Basic.lean#L29-L30
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Basic.lean#L29-L30

module
public import Definitions.hex_22.hex_a6.Def_Dirichlet_Average_Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Definitions.hex_90.hex_43.Def_Carlson_R_Basic
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.carlsonRIntegral_eq_Gamma_mul_reg (t : ℂ) (b z : ι → ℂ) :
    carlsonRIntegral t b z = Gamma (∑ i, b i) * regCarlsonRIntegral t b z := by sorry
