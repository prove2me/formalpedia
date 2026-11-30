-- Prove2me | Theorems.hex_fa.hex_41.Thm_DirichletTransform_analyticOnNhd_regCarlsonR
-- name    : DirichletTransform.analyticOnNhd_regCarlsonR
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:50:13.34352+00:00
-- url     : https://prove2.me/theorems/fa414551-9948-436a-a891-4e052cdc8f73
-- title:
--   Dirichlet Transform: analytic On Nhd reg Carlson R
-- statement:
--   Analytic form of entire dependence on the Dirichlet parameters.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/Basic.lean#L45-L47
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/Basic.lean#L45-L47

module
public import Definitions.hex_22.hex_a6.Def_Dirichlet_Average_Basic
public import Definitions.hex_c9.hex_d0.Def_Dirichlet_Polynomial
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Definitions.hex_30.hex_13.Def_Carlson_RPolynomial_Basic
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.analyticOnNhd_regCarlsonR (n : ℕ) (z : ι → ℂ) :
    AnalyticOnNhd ℂ (regCarlsonR n z) Set.univ := by sorry
