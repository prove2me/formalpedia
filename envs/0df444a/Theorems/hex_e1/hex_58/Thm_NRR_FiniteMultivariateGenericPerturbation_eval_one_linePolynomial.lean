-- Prove2me | Theorems.hex_e1.hex_58.Thm_NRR_FiniteMultivariateGenericPerturbation_eval_one_linePolynomial
-- name    : NRR.FiniteMultivariateGenericPerturbation.eval_one_linePolynomial
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T22:33:29.588834+00:00
-- url     : https://prove2.me/theorems/e158e5a7-d9a7-4b46-bcd5-e4b3997475fb
-- title:
--   Finite Multivariate Generic Perturbation: eval one line Polynomial
-- statement:
--   At parameter one, the line polynomial evaluates at the target assignment.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/FiniteMultivariateGenericPerturbation.lean#L82-L88
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/FiniteMultivariateGenericPerturbation.lean#L82-L88

import Definitions.hex_39.hex_9a.Def_NRR_PrimePolyhedron_FoxNeuwirth_FiniteGenericPerturbation
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Polynomial
import Definitions.hex_08.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_FiniteMultivariateGenericPerturbation
set_option autoImplicit true
open NRR
open NRR.FiniteMultivariateGenericPerturbation
open scoped BigOperators
open Polynomial MvPolynomial
variable {J I : Type*} [Fintype I]

theorem NRR.FiniteMultivariateGenericPerturbation.eval_one_linePolynomial
    (a b : J → Real) (P : MvPolynomial J Real) :
    Polynomial.eval 1 (linePolynomial a b P) = MvPolynomial.eval b P := by sorry
