-- Prove2me | Theorems.hex_f0.hex_9c.Thm_DirichletTransform_carlsonEulerPoissonOperator_self
-- name    : DirichletTransform.carlsonEulerPoissonOperator_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:48:30.47505+00:00
-- url     : https://prove2.me/theorems/f09cdfaa-0668-4d50-a61c-e485e16faa12
-- title:
--   Dirichlet Transform: carlson Euler Poisson Operator self
-- statement:
--   The diagonal members of the Euler--Poisson system vanish identically.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/DifferentialOperators.lean#L231-L234
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/DifferentialOperators.lean#L231-L234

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

theorem DirichletTransform.carlsonEulerPoissonOperator_self (i : ι) (b z : ι → ℂ)
    (G : (ι → ℂ) → ℂ) :
    carlsonEulerPoissonOperator i i b z G = 0 := by sorry
