-- Prove2me | Theorems.hex_e6.hex_56.Thm_DirichletTransform_IsRegCarlsonRContinuation_eq_regCarlsonR_natCast
-- name    : DirichletTransform.IsRegCarlsonRContinuation.eq_regCarlsonR_natCast
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:13:11.209569+00:00
-- url     : https://prove2.me/theorems/e656ae2f-4974-5e2d-aaf6-5b2d3d50ff1f
-- title:
--   Is Reg Carlson RContinuation: eq reg Carlson R nat Cast
-- statement:
--   Any entire regularized continuation at a natural exponent equals the corresponding
--   regularized R-polynomial.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Continuation.lean#L121-L125
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Continuation.lean#L121-L125

module
public import Definitions.hex_9b.hex_60.Def_Carlson_R_Integral
public import Definitions.hex_48.hex_ae.Def_Carlson_R_Continuation
set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.IsRegCarlsonRContinuation.eq_regCarlsonR_natCast
    {n : ℕ} {z : ι → ℂ} {G : (ι → ℂ) → ℂ}
    (hG : IsRegCarlsonRContinuation (n : ℂ) z G) :
    G = regCarlsonR n z := by sorry
