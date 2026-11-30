-- Prove2me | Theorems.hex_ef.hex_f0.Thm_DirichletTransform_IsRegCarlsonRContinuation_analyticOnNhd
-- name    : DirichletTransform.IsRegCarlsonRContinuation.analyticOnNhd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:11:13.917587+00:00
-- url     : https://prove2.me/theorems/eff0ad80-84fa-53f9-b311-46bff26e9933
-- title:
--   Is Reg Carlson RContinuation: analytic On Nhd
-- statement:
--   A regularized Carlson `R_t` continuation is entire in the Dirichlet parameters.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Continuation.lean#L32-L34
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Continuation.lean#L32-L34

module
public import Definitions.hex_9b.hex_60.Def_Carlson_R_Integral
public import Definitions.hex_48.hex_ae.Def_Carlson_R_Continuation
public import Theorems.hex_17.hex_50.Thm_DirichletTransform_IsRegCarlsonContinuation_analyticOnNhd

set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.IsRegCarlsonRContinuation.analyticOnNhd {t : ℂ} {z : ι → ℂ}
    {G : (ι → ℂ) → ℂ} (hG : IsRegCarlsonRContinuation t z G) :
    AnalyticOnNhd ℂ G Set.univ := by sorry
