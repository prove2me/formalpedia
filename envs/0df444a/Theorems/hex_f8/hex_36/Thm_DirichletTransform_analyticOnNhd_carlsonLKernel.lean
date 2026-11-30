-- Prove2me | Theorems.hex_f8.hex_36.Thm_DirichletTransform_analyticOnNhd_carlsonLKernel
-- name    : DirichletTransform.analyticOnNhd_carlsonLKernel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:35:02.977835+00:00
-- url     : https://prove2.me/theorems/f8368f9d-2a3f-5d46-ac7f-e43771f70468
-- title:
--   Dirichlet Transform: analytic On Nhd carlson LKernel
-- statement:
--   The power-logarithm kernel is holomorphic on the principal slit plane.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/Deriv.lean#L28-L35
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/Deriv.lean#L28-L35

module
public import Definitions.hex_96.hex_92.Def_Carlson_L_Basic
public import Definitions.hex_4e.hex_8d.Def_Dirichlet_Average_Deriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Definitions.hex_a6.hex_9a.Def_Carlson_L_Deriv
set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.analyticOnNhd_carlsonLKernel (t : ℂ) :
    AnalyticOnNhd ℂ (carlsonLKernel t) slitPlane := by sorry
