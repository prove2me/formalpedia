-- Prove2me | Theorems.hex_fe.hex_6e.Thm_SeveralComplexVariables_complexJacobian_apply
-- name    : SeveralComplexVariables.complexJacobian_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:06:57.617821+00:00
-- url     : https://prove2.me/theorems/fe6e7f36-ee95-4b80-9972-48c66d8ee0ea
-- title:
--   Several Complex Variables: complex Jacobian apply
-- statement:
--   Entries of the complex Jacobian are the coordinate entries of the Fréchet derivative.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Derivatives.lean#L191-L195
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Derivatives.lean#L191-L195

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

theorem SeveralComplexVariables.complexJacobian_apply {κ : Type*} [Fintype κ]
    {f : (ι → ℂ) → (κ → ℂ)} {z : ι → ℂ} (hf : DifferentiableAt ℂ f z)
    (j : κ) (i : ι) : complexJacobian f z j i = fderiv ℂ f z (Pi.single i 1) j := by sorry
