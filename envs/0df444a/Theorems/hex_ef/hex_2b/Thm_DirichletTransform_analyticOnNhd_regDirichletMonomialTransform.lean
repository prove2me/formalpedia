-- Prove2me | Theorems.hex_ef.hex_2b.Thm_DirichletTransform_analyticOnNhd_regDirichletMonomialTransform
-- name    : DirichletTransform.analyticOnNhd_regDirichletMonomialTransform
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:26:32.397386+00:00
-- url     : https://prove2.me/theorems/ef2b1c66-5ed7-5f50-9e90-ddd7ccd7462f
-- title:
--   Dirichlet Transform: analytic On Nhd reg Dirichlet Monomial Transform
-- statement:
--   The regularized Dirichlet monomial transform is analytic in all Dirichlet parameters.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Polynomial.lean#L182-L201
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Polynomial.lean#L182-L201

module
public import Definitions.hex_14.hex_4c.Def_Dirichlet_Complex
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Analytic.Polynomial
public import Definitions.hex_c9.hex_d0.Def_Dirichlet_Polynomial
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory MeasureTheory.Measure Set Filter
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.analyticOnNhd_regDirichletMonomialTransform (m : ι → ℕ) :
    AnalyticOnNhd ℂ (regDirichletMonomialTransform m) Set.univ := by sorry
