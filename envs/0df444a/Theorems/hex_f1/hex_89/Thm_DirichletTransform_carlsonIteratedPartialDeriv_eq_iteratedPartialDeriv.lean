-- Prove2me | Theorems.hex_f1.hex_89.Thm_DirichletTransform_carlsonIteratedPartialDeriv_eq_iteratedPartialDeriv
-- name    : DirichletTransform.carlsonIteratedPartialDeriv_eq_iteratedPartialDeriv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:52:32.84044+00:00
-- url     : https://prove2.me/theorems/f189da0b-ce89-4400-ad34-34acf09b7365
-- title:
--   Dirichlet Transform: carlson Iterated Partial Deriv eq iterated Partial Deriv
-- statement:
--   Carlson and SCV use the same order convention for repeated coordinate differentiation.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/DifferentialOperators.lean#L134-L142
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/DifferentialOperators.lean#L134-L142

module
public import Definitions.hex_22.hex_a6.Def_Dirichlet_Average_Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Definitions.hex_f0.hex_e2.Def_Dirichlet_Average_DifferentialOperators
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open DirichletTransform
open Complex
open scoped Classical
variable {ι : Type*} [Fintype ι]
omit [Fintype ι]

theorem DirichletTransform.carlsonIteratedPartialDeriv_eq_iteratedPartialDeriv (is : List ι)
    (G : (ι → ℂ) → ℂ) :
    carlsonIteratedPartialDeriv is G = SeveralComplexVariables.iteratedPartialDeriv is G := by sorry
