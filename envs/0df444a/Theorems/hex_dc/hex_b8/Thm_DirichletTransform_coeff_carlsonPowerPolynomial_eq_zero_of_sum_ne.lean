-- Prove2me | Theorems.hex_dc.hex_b8.Thm_DirichletTransform_coeff_carlsonPowerPolynomial_eq_zero_of_sum_ne
-- name    : DirichletTransform.coeff_carlsonPowerPolynomial_eq_zero_of_sum_ne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:49:35.318534+00:00
-- url     : https://prove2.me/theorems/dcb88d22-9ad2-4a3c-a22b-3fa71aa8c2ad
-- title:
--   Dirichlet Transform: coeff carlson Power Polynomial eq zero of sum ne
-- statement:
--   Only multi-indices of total degree `n` can occur in Carlson's degree-`n` power
--   polynomial.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/Coefficients.lean#L37-L40
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/Coefficients.lean#L37-L40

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

theorem DirichletTransform.coeff_carlsonPowerPolynomial_eq_zero_of_sum_ne (n : ℕ) (z : ι → ℂ)
    (m : ι →₀ ℕ) (hm : m.sum (fun _ e ↦ e) ≠ n) :
    (carlsonPowerPolynomial n z).coeff m = 0 := by sorry
