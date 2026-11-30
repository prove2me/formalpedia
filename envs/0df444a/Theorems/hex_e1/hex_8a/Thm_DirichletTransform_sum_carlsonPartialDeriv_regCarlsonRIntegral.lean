-- Prove2me | Theorems.hex_e1.hex_8a.Thm_DirichletTransform_sum_carlsonPartialDeriv_regCarlsonRIntegral
-- name    : DirichletTransform.sum_carlsonPartialDeriv_regCarlsonRIntegral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:10:52.61641+00:00
-- url     : https://prove2.me/theorems/e18a7f6c-f880-53bb-bfdf-5eb857b57025
-- title:
--   Dirichlet Transform: sum carlson Partial Deriv reg Carlson RIntegral
-- statement:
--   Carlson's translation differential identity, the first equation of Theorem 5.9-2.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Relations.lean#L198-L206
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Relations.lean#L198-L206

module
public import Definitions.hex_95.hex_6f.Def_Carlson_R_Deriv
public import Definitions.hex_30.hex_c7.Def_Dirichlet_Average_Associated
public import Definitions.hex_0d.hex_03.Def_Carlson_R_Relations
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.sum_carlsonPartialDeriv_regCarlsonRIntegral
    (t : ℂ) {b z : ι → ℂ} (hb : b ∈ mvBetaConvergent)
    (hz : z ∈ carlsonRVariableDomain) :
    ∑ i, carlsonPartialDeriv i (regCarlsonRIntegral t b) z =
      t * regCarlsonRIntegral (t - 1) b z := by sorry
