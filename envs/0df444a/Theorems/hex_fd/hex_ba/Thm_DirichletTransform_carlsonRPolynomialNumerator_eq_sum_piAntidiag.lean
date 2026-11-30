-- Prove2me | Theorems.hex_fd.hex_ba.Thm_DirichletTransform_carlsonRPolynomialNumerator_eq_sum_piAntidiag
-- name    : DirichletTransform.carlsonRPolynomialNumerator_eq_sum_piAntidiag
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:57:10.288867+00:00
-- url     : https://prove2.me/theorems/fdbac5fe-d340-5398-b016-053eaf771a3c
-- title:
--   Dirichlet Transform: carlson RPolynomial Numerator eq sum pi Antidiag
-- statement:
--   The Pochhammer numerator is the complete degree-`n` multinomial expansion.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/Generating.lean#L36-L40
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/Generating.lean#L36-L40

module
public import Definitions.hex_a6.hex_5e.Def_Carlson_RPolynomial_Estimates
public import Mathlib.Algebra.Order.Antidiag.Finsupp
public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Data.Nat.Choose.Multinomial
public import Definitions.hex_02.hex_a3.Def_Pochhammer_BinomialSeries
public import Definitions.hex_f2.hex_d4.Def_Carlson_RPolynomial_Generating
set_option autoImplicit true
@[expose] public section
open Complex Filter Finset
open scoped Classical Topology Nat
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.carlsonRPolynomialNumerator_eq_sum_piAntidiag (n : ℕ) (b z : ι → ℂ) :
    carlsonRPolynomialNumerator n b z =
      carlsonGeneratingCoeff (univ : Finset ι) b z n := by sorry
