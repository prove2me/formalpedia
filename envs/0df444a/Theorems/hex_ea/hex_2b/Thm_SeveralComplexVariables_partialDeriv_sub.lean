-- Prove2me | Theorems.hex_ea.hex_2b.Thm_SeveralComplexVariables_partialDeriv_sub
-- name    : SeveralComplexVariables.partialDeriv_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:06:50.291417+00:00
-- url     : https://prove2.me/theorems/ea2b13b4-2c5c-44bc-ae1c-e5069e476ed7
-- title:
--   Several Complex Variables: partial Deriv sub
-- statement:
--   Coordinate differentiation respects subtraction at differentiability points.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Derivatives.lean#L66-L70
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Derivatives.lean#L66-L70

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

theorem SeveralComplexVariables.partialDeriv_sub {f g : (ι → ℂ) → F} {z : ι → ℂ}
    (hf : DifferentiableAt ℂ f z) (hg : DifferentiableAt ℂ g z) (i : ι) :
    partialDeriv i (f - g) z = partialDeriv i f z - partialDeriv i g z := by sorry
