-- Prove2me | Theorems.hex_f2.hex_07.Thm_SeveralComplexVariables_fderiv_eq_sum_partialDeriv
-- name    : SeveralComplexVariables.fderiv_eq_sum_partialDeriv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:58:02.2615+00:00
-- url     : https://prove2.me/theorems/f2073d2d-509c-4534-9998-54a790b9d3c6
-- title:
--   Several Complex Variables: fderiv eq sum partial Deriv
-- statement:
--   The Fréchet derivative is recovered from the coordinate derivatives.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Derivatives.lean#L57-L63
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Derivatives.lean#L57-L63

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

theorem SeveralComplexVariables.fderiv_eq_sum_partialDeriv {f : (ι → ℂ) → F} {z : ι → ℂ}
    (hf : DifferentiableAt ℂ f z) (v : ι → ℂ) :
    fderiv ℂ f z v = ∑ i, v i • partialDeriv i f z := by sorry
