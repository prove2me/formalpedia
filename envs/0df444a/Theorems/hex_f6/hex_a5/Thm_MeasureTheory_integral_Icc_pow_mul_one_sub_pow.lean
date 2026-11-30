-- Prove2me | Theorems.hex_f6.hex_a5.Thm_MeasureTheory_integral_Icc_pow_mul_one_sub_pow
-- name    : MeasureTheory.integral_Icc_pow_mul_one_sub_pow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:02:15.845767+00:00
-- url     : https://prove2.me/theorems/f6a552ba-1ec5-521e-a553-936c58a22756
-- title:
--   Measure Theory: integral Icc pow mul one sub pow
-- statement:
--   The beta integral at positive integer parameters, in a form convenient for simplex
--   monomial integrals.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/BetaIntegral.lean#L242-L251
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/BetaIntegral.lean#L242-L251

module
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Probability.Distributions.Beta
public import Definitions.hex_1c.hex_db.Def_Pochhammer_BetaIntegral
set_option autoImplicit true
@[expose] public section
open MeasureTheory
public section
noncomputable section
open MeasureTheory

theorem MeasureTheory.integral_Icc_pow_mul_one_sub_pow (a b : ℕ) :
    ∫ t in Set.Icc (0 : ℝ) 1, t ^ a * (1 - t) ^ b =
      (Nat.factorial a * Nat.factorial b : ℝ) / Nat.factorial (a + b + 1) := by sorry
