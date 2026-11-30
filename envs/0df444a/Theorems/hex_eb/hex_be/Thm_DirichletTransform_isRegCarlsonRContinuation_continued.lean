-- Prove2me | Theorems.hex_eb.hex_be.Thm_DirichletTransform_isRegCarlsonRContinuation_continued
-- name    : DirichletTransform.isRegCarlsonRContinuation_continued
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:11:05.303142+00:00
-- url     : https://prove2.me/theorems/ebbe1cb4-2c42-5113-9db2-7abe83b05f38
-- title:
--   Dirichlet Transform: is Reg Carlson RContinuation continued
-- statement:
--   The selected function is an entire regularized continuation of the native integral.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Continuation.lean#L86-L89
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Continuation.lean#L86-L89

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

theorem DirichletTransform.isRegCarlsonRContinuation_continued (t : ℂ) {z : ι → ℂ}
    (hz : z ∈ carlsonRVariableDomain) :
    IsRegCarlsonRContinuation t z (regCarlsonRContinued t z hz) := by sorry
