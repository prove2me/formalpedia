-- Prove2me | Theorems.hex_f1.hex_ec.Thm_DirichletTransform_TwoVariable_affine_pair_ne_zero_of_mem_TVariableDomain
-- name    : DirichletTransform.TwoVariable.affine_pair_ne_zero_of_mem_TVariableDomain
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:33:06.318536+00:00
-- url     : https://prove2.me/theorems/f1ec8484-e328-554d-9628-9bcc4189d078
-- title:
--   Two Variable: affine pair ne zero of mem TVariable Domain
-- statement:
--   On the two-variable T-domain, every affine combination occurring in the Euler-simplex
--   integral is nonzero.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/T.lean#L36-L40
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/T.lean#L36-L40

module
public import Definitions.hex_7e.hex_18.Def_Carlson_TwoVariable_Basic
public import Definitions.hex_28.hex_1c.Def_Carlson_T
public import Definitions.hex_89.hex_c4.Def_Carlson_TwoVariable_T
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable

theorem DirichletTransform.TwoVariable.affine_pair_ne_zero_of_mem_TVariableDomain
    {x y : ℂ} (hxy : TVariableDomain x y)
    {u : Fin 2 → ℝ} (hu : u ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 2)) :
    carlsonAffineForm (pair x y) u ≠ 0 := by sorry
