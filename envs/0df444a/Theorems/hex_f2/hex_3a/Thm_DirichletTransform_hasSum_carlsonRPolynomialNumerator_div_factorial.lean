-- Prove2me | Theorems.hex_f2.hex_3a.Thm_DirichletTransform_hasSum_carlsonRPolynomialNumerator_div_factorial
-- name    : DirichletTransform.hasSum_carlsonRPolynomialNumerator_div_factorial
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:57:23.663526+00:00
-- url     : https://prove2.me/theorems/f23a023e-8518-413b-9f99-0e288d1d2eca
-- title:
--   Dirichlet Transform: has Sum carlson RPolynomial Numerator div factorial
-- statement:
--   Carlson's generating relation 6.6-1 in the division-free Pochhammer-numerator
--   normalization.
--
--   The hypothesis puts every scalar binomial series inside its disk of convergence.  The
--   coefficient of `t ^ n` is the Pochhammer numerator divided by `n!`; consequently this
--   statement continues to make sense at exceptional values of the total parameter.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/Generating.lean#L250-L257
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/Generating.lean#L250-L257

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

theorem DirichletTransform.hasSum_carlsonRPolynomialNumerator_div_factorial (b z : ι → ℂ) (t : ℂ)
    (ht : ∀ i, ‖t * z i‖ < 1) :
    HasSum (fun n : ℕ =>
      carlsonRPolynomialNumerator n b z / (n.factorial : ℂ) * t ^ n)
      (carlsonRGeneratingKernel b z t) := by sorry
