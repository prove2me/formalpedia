-- Prove2me | Theorems.hex_df.hex_3d.Thm_DirichletTransform_regDirichletMonomialTransform_zero
-- name    : DirichletTransform.regDirichletMonomialTransform_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:34:16.063052+00:00
-- url     : https://prove2.me/theorems/df3de5af-6107-46b4-92f0-a75200773551
-- title:
--   Dirichlet Transform: reg Dirichlet Monomial Transform zero
-- statement:
--   The regularized transform of the constant monomial is the reciprocal Gamma factor.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Polynomial.lean#L47-L50
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Polynomial.lean#L47-L50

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

theorem DirichletTransform.regDirichletMonomialTransform_zero (b : ι → ℂ) :
    regDirichletMonomialTransform (fun _ ↦ 0) b = (Gamma (∑ i, b i))⁻¹ := by sorry
