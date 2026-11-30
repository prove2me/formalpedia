-- Prove2me | Theorems.hex_e1.hex_de.Thm_DirichletTransform_regCarlsonRContinued_natCast
-- name    : DirichletTransform.regCarlsonRContinued_natCast
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:14:05.06846+00:00
-- url     : https://prove2.me/theorems/e1de48a8-8a21-4dce-a9a6-31533646b1dd
-- title:
--   Dirichlet Transform: reg Carlson RContinued nat Cast
-- statement:
--   At natural exponents the selected continuation recovers the existing R-polynomial.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Continuation.lean#L128-L131
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Continuation.lean#L128-L131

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

theorem DirichletTransform.regCarlsonRContinued_natCast (n : ℕ) {z : ι → ℂ}
    (hz : z ∈ carlsonRVariableDomain) :
    regCarlsonRContinued (n : ℂ) z hz = regCarlsonR n z := by sorry
