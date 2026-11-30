-- Prove2me | Theorems.hex_dd.hex_3b.Thm_DirichletTransform_isRegCarlsonContinuation_deriv_LKernel
-- name    : DirichletTransform.isRegCarlsonContinuation_deriv_LKernel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:51:43.972505+00:00
-- url     : https://prove2.me/theorems/dd3bb408-fa71-4b72-bfb7-05cf385d6b51
-- title:
--   Dirichlet Transform: is Reg Carlson Continuation deriv LKernel
-- statement:
--   The derivative kernel has an entire continuation expressed through L and R.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/Associated.lean#L28-L37
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/Associated.lean#L28-L37

module
public import Definitions.hex_f0.hex_fe.Def_Carlson_L_Relations
public import Definitions.hex_a6.hex_9a.Def_Carlson_L_Deriv
public import Definitions.hex_2d.hex_05.Def_Dirichlet_Average_ContinuedRelations
public import Definitions.hex_98.hex_ce.Def_Carlson_L_Associated
set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.isRegCarlsonContinuation_deriv_LKernel (t : ℂ) {z : ι → ℂ}
    (hz : z ∈ carlsonRVariableDomain) :
    IsRegCarlsonContinuation (deriv (carlsonLKernel t)) z
      (fun b => t * regCarlsonLContinued (t - 1) z hz b + regCarlsonRContinued (t - 1) z hz b) := by sorry
