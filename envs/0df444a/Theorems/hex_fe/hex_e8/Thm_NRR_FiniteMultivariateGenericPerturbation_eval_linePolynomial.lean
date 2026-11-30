-- Prove2me | Theorems.hex_fe.hex_e8.Thm_NRR_FiniteMultivariateGenericPerturbation_eval_linePolynomial
-- name    : NRR.FiniteMultivariateGenericPerturbation.eval_linePolynomial
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T22:33:06.247708+00:00
-- url     : https://prove2.me/theorems/fee89c51-d3c1-4eb2-b549-81c8cd07dcf0
-- title:
--   Finite Multivariate Generic Perturbation: eval line Polynomial
-- statement:
--   Evaluation of the line polynomial is multivariate evaluation at the affine line.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/FiniteMultivariateGenericPerturbation.lean#L63-L79
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/FiniteMultivariateGenericPerturbation.lean#L63-L79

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

theorem NRR.FiniteMultivariateGenericPerturbation.eval_linePolynomial
    (a b : J → Real) (P : MvPolynomial J Real) (t : Real) :
    Polynomial.eval t (linePolynomial a b P) =
      MvPolynomial.eval (fun j => a j + t * (b j - a j)) P := by sorry
