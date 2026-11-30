-- Prove2me | Theorems.hex_e4.hex_e8.Thm_DirichletTransform_regCarlsonRIntegral_natCast
-- name    : DirichletTransform.regCarlsonRIntegral_natCast
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:59:00.766129+00:00
-- url     : https://prove2.me/theorems/e4e88e28-5e5a-54ce-b1ca-c16c49628729
-- title:
--   Dirichlet Transform: reg Carlson RIntegral nat Cast
-- statement:
--   For a natural exponent, the general-power integral is the polynomial Carlson average.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Integral.lean#L22-L28
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Integral.lean#L22-L28

module
public import Definitions.hex_90.hex_43.Def_Carlson_R_Basic
public import Definitions.hex_30.hex_13.Def_Carlson_RPolynomial_Basic
public import Definitions.hex_83.hex_70.Def_Dirichlet_Average_Continuation
public import Definitions.hex_9b.hex_60.Def_Carlson_R_Integral
set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.regCarlsonRIntegral_natCast (n : ℕ) (z : ι → ℂ)
    {b : ι → ℂ} (hb : b ∈ mvBetaConvergent) :
    regCarlsonRIntegral (n : ℂ) b z = regCarlsonR n z b := by sorry
