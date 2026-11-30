-- Prove2me | Theorems.hex_fe.hex_14.Thm_DirichletTransform_regCarlsonR_update_of_param_zero
-- name    : DirichletTransform.regCarlsonR_update_of_param_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:28:26.193597+00:00
-- url     : https://prove2.me/theorems/fe145ca3-5772-5e69-9085-c710bff1f15d
-- title:
--   Dirichlet Transform: reg Carlson R update of param zero
-- statement:
--   Regularized `R` polynomials do not depend on nodes with zero parameter.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/ZeroParameter.lean#L49-L53
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/ZeroParameter.lean#L49-L53

module
public import Definitions.hex_d4.hex_f8.Def_Carlson_Aggregation
public import Definitions.hex_f2.hex_d4.Def_Carlson_RPolynomial_Generating
public import Definitions.hex_a0.hex_2e.Def_Carlson_RPolynomial_TaylorContinuation
public import Definitions.hex_78.hex_5c.Def_Carlson_ZeroParameter
set_option autoImplicit true
@[expose] public section
open Complex Finset Polynomial
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.regCarlsonR_update_of_param_zero (n : ℕ) {b : ι → ℂ}
    (z : ι → ℂ) (i : ι) (hbi : b i = 0) (w : ℂ) :
    regCarlsonR n (Function.update z i w) b = regCarlsonR n z b := by sorry
