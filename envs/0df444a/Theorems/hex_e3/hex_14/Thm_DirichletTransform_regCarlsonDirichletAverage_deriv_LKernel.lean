-- Prove2me | Theorems.hex_e3.hex_14.Thm_DirichletTransform_regCarlsonDirichletAverage_deriv_LKernel
-- name    : DirichletTransform.regCarlsonDirichletAverage_deriv_LKernel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:11:28.149046+00:00
-- url     : https://prove2.me/theorems/e3144dad-e750-5996-a123-89a886b1fab6
-- title:
--   Dirichlet Transform: reg Carlson Dirichlet Average deriv LKernel
-- statement:
--   Averaging the derivative of the kernel gives the inhomogeneous lowering formula.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/Deriv.lean#L79-L95
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/Deriv.lean#L79-L95

module
public import Definitions.hex_96.hex_92.Def_Carlson_L_Basic
public import Definitions.hex_4e.hex_8d.Def_Dirichlet_Average_Deriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Definitions.hex_a6.hex_9a.Def_Carlson_L_Deriv
set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.regCarlsonDirichletAverage_deriv_LKernel (t : ℂ) {b z : ι → ℂ}
    (hb : b ∈ mvBetaConvergent) (hz : z ∈ carlsonRVariableDomain) :
    regCarlsonDirichletAverage b z (deriv (carlsonLKernel t)) =
      t * regCarlsonLIntegral (t - 1) b z + regCarlsonRIntegral (t - 1) b z := by sorry
