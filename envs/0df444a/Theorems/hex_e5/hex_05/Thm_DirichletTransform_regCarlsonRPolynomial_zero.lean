-- Prove2me | Theorems.hex_e5.hex_05.Thm_DirichletTransform_regCarlsonRPolynomial_zero
-- name    : DirichletTransform.regCarlsonRPolynomial_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:49:29.872155+00:00
-- url     : https://prove2.me/theorems/e50501c3-5f31-4530-a78b-a631c6d649c6
-- title:
--   Dirichlet Transform: reg Carlson RPolynomial zero
-- statement:
--   The regularized Carlson polynomial of degree zero is the reciprocal Gamma factor.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/Coefficients.lean#L175-L179
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/Coefficients.lean#L175-L179

module
public import Definitions.hex_30.hex_13.Def_Carlson_RPolynomial_Basic
public import Mathlib.Algebra.MvPolynomial.Coeff
public import Mathlib.Algebra.Order.Antidiag.Finsupp
public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Data.Nat.Choose.Multinomial
public import Definitions.hex_01.hex_04.Def_Carlson_RPolynomial_Coefficients
set_option autoImplicit true
@[expose] public section
open Complex Finset
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.regCarlsonRPolynomial_zero (b z : ι → ℂ) :
    regCarlsonRPolynomial 0 b z = (Gamma (∑ i, b i))⁻¹ := by sorry
