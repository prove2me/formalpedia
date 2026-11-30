-- Prove2me | Theorems.hex_f8.hex_c8.Thm_DirichletTransform_regCarlsonLContinued_eq_integral
-- name    : DirichletTransform.regCarlsonLContinued_eq_integral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:35:26.576318+00:00
-- url     : https://prove2.me/theorems/f8c84a6a-2025-5c8a-b262-91f19ffa892d
-- title:
--   Dirichlet Transform: reg Carlson LContinued eq integral
-- statement:
--   On the convergence region the continued function equals the power-log integral.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/Continuation.lean#L84-L89
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/Continuation.lean#L84-L89

module
public import Definitions.hex_96.hex_92.Def_Carlson_L_Basic
public import Definitions.hex_67.hex_14.Def_Carlson_R_JointParameter
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
public import Definitions.hex_b7.hex_38.Def_Carlson_L_Continuation
set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.regCarlsonLContinued_eq_integral (t : ℂ) {b z : ι → ℂ}
    (hz : z ∈ carlsonRVariableDomain) (hb : b ∈ mvBetaConvergent) :
    regCarlsonLContinued t z hz b = regCarlsonLIntegral t b z := by sorry
