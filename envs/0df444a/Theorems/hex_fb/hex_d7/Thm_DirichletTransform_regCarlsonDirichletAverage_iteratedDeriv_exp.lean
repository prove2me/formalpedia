-- Prove2me | Theorems.hex_fb.hex_d7.Thm_DirichletTransform_regCarlsonDirichletAverage_iteratedDeriv_exp
-- name    : DirichletTransform.regCarlsonDirichletAverage_iteratedDeriv_exp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:57:44.33142+00:00
-- url     : https://prove2.me/theorems/fbd7a03d-2aa3-5559-a4f1-2230beb6e26f
-- title:
--   Dirichlet Transform: reg Carlson Dirichlet Average iterated Deriv exp
-- statement:
--   Carlson's Theorem 5.8-2 in regularized integral form: replacing the averaged exponential
--   by any of its iterated derivatives does not change the `S` integral.  Carlson denotes the
--   left-hand side by `S⁽ⁿ⁾` and writes `S⁽ⁿ⁾ = S`.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/S/Basic.lean#L72-L77
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/S/Basic.lean#L72-L77

module
public import Definitions.hex_3a.hex_81.Def_Dirichlet_Average_Associated_Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Definitions.hex_a0.hex_e9.Def_Carlson_S_Basic
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.regCarlsonDirichletAverage_iteratedDeriv_exp
    (n : ℕ) (b z : ι → ℂ) :
    regCarlsonDirichletAverage b z (iteratedDeriv n exp) =
      regCarlsonSIntegral b z := by sorry
