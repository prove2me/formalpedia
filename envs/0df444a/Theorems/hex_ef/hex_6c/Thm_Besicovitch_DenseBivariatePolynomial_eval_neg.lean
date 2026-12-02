-- Prove2me | Theorems.hex_ef.hex_6c.Thm_Besicovitch_DenseBivariatePolynomial_eval_neg
-- name    : Besicovitch.DenseBivariatePolynomial.eval_neg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:55:11.99984+00:00
-- url     : https://prove2.me/theorems/ef6ca0da-bb21-5851-91f3-cc3c0df16dd5
-- title:
--   Dense Bivariate Polynomial: eval neg
-- statement:
--   The Dense Bivariate Polynomial construction uses the eval neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/DensePolynomial.lean#L220-L227
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/DensePolynomial.lean#L220-L227

module
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Data.Rat.Cast.Order
public import Definitions.hex_2e.hex_c6.Def_Besicovitch_Certificates_DensePolynomial
set_option autoImplicit false
@[expose] public section
public section
open Besicovitch
open Besicovitch.DenseBivariatePolynomial

theorem Besicovitch.DenseBivariatePolynomial.eval_neg (p : DenseBivariatePolynomial) (x y : ℝ) :
    eval (neg p) x y = -eval p x y := by sorry
