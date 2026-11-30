-- Prove2me | Theorems.hex_f8.hex_47.Thm_Real_lintegral_Icc_rpow_mul_sub_rpow
-- name    : Real.lintegral_Icc_rpow_mul_sub_rpow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:08:34.116853+00:00
-- url     : https://prove2.me/theorems/f847eac5-0a5d-5801-be48-34288842d7fb
-- title:
--   Real: lintegral Icc rpow mul sub rpow
-- statement:
--   The nonnegative Beta integral on an arbitrary positive interval.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/BetaIntegral.lean#L224-L234
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/BetaIntegral.lean#L224-L234

module
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Probability.Distributions.Beta
public import Definitions.hex_1c.hex_db.Def_Pochhammer_BetaIntegral
set_option autoImplicit true
@[expose] public section
open MeasureTheory
public section
noncomputable section
open Real

theorem Real.lintegral_Icc_rpow_mul_sub_rpow {a c s : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hs : 0 < s) :
    ∫⁻ x in Set.Icc 0 s, ENNReal.ofReal (x ^ (a - 1) * (s - x) ^ (c - 1)) =
      ENNReal.ofReal (s ^ (a + c - 1) * ProbabilityTheory.beta a c) := by sorry
