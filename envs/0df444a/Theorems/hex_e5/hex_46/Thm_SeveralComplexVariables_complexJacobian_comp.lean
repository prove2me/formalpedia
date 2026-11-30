-- Prove2me | Theorems.hex_e5.hex_46.Thm_SeveralComplexVariables_complexJacobian_comp
-- name    : SeveralComplexVariables.complexJacobian_comp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:15:25.166064+00:00
-- url     : https://prove2.me/theorems/e546e5e8-0a37-4419-a30c-9f8ccb5d6b60
-- title:
--   Several Complex Variables: complex Jacobian comp
-- statement:
--   Jacobians compose by matrix multiplication.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Derivatives.lean#L209-L216
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Derivatives.lean#L209-L216

module
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Definitions.hex_ec.hex_32.Def_SeveralComplexVariables_Basic
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Filter Function Set
open scoped Classical Topology
open SeveralComplexVariables
variable {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℂ F]
variable [CompleteSpace F]

theorem SeveralComplexVariables.complexJacobian_comp {κ ν : Type*} [Fintype κ] [Fintype ν]
    {f : (ι → ℂ) → (κ → ℂ)} {g : (κ → ℂ) → (ν → ℂ)} {z : ι → ℂ}
    (hg : DifferentiableAt ℂ g (f z)) (hf : DifferentiableAt ℂ f z) :
    complexJacobian (g ∘ f) z = complexJacobian g (f z) * complexJacobian f z := by sorry
