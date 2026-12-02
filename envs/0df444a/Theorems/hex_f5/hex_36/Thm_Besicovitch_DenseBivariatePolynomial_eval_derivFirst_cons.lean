-- Prove2me | Theorems.hex_f5.hex_36.Thm_Besicovitch_DenseBivariatePolynomial_eval_derivFirst_cons
-- name    : Besicovitch.DenseBivariatePolynomial.eval_derivFirst_cons
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:54:55.571393+00:00
-- url     : https://prove2.me/theorems/f536b397-5878-5397-a59e-aae0505f9a0b
-- title:
--   Dense Bivariate Polynomial: eval deriv First cons
-- statement:
--   The Dense Bivariate Polynomial construction uses the eval deriv First cons property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/DensePolynomial.lean#L259-L262
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/DensePolynomial.lean#L259-L262

module
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Data.Rat.Cast.Order
public import Definitions.hex_2e.hex_c6.Def_Besicovitch_Certificates_DensePolynomial
set_option autoImplicit false
@[expose] public section
public section
open Besicovitch
open Besicovitch.DenseBivariatePolynomial

theorem Besicovitch.DenseBivariatePolynomial.eval_derivFirst_cons (a : DenseUnivariate) (p : DenseBivariatePolynomial)
    (x y : ℝ) :
    eval (derivFirst (a :: p)) x y = eval p x y + x * eval (derivFirst p) x y := by sorry
