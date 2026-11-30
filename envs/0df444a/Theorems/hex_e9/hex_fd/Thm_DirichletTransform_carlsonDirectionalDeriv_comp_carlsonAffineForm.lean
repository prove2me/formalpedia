-- Prove2me | Theorems.hex_e9.hex_fd.Thm_DirichletTransform_carlsonDirectionalDeriv_comp_carlsonAffineForm
-- name    : DirichletTransform.carlsonDirectionalDeriv_comp_carlsonAffineForm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:14:22.859995+00:00
-- url     : https://prove2.me/theorems/e9fd96c3-0955-5be5-aa42-d226c0b557e3
-- title:
--   Dirichlet Transform: carlson Directional Deriv comp carlson Affine Form
-- statement:
--   Evaluation of a constant-coefficient directional derivative on a Carlson kernel.  This is
--   the first-order pointwise identity behind Carlson's more general formula (5.3-4).
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/DifferentialOperators.lean#L199-L209
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/DifferentialOperators.lean#L199-L209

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

theorem DirichletTransform.carlsonDirectionalDeriv_comp_carlsonAffineForm
    (a : ι → ℂ) {f : ℂ → ℂ} {f' : ℂ} {z : ι → ℂ} {u : ι → ℝ}
    (hf : HasDerivAt f f' (carlsonAffineForm z u)) :
    carlsonDirectionalDeriv a (fun z => f (carlsonAffineForm z u)) z =
      (∑ i, a i * (u i : ℂ)) * f' := by sorry
