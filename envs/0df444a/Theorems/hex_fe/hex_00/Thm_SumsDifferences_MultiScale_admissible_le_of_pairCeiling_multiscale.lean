-- Prove2me | Theorems.hex_fe.hex_00.Thm_SumsDifferences_MultiScale_admissible_le_of_pairCeiling_multiscale
-- name    : SumsDifferences.MultiScale.admissible_le_of_pairCeiling_multiscale
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:58:20.720838+00:00
-- url     : https://prove2.me/theorems/fe008382-4460-4f53-972c-7a865deddcca
-- title:
--   Multi Scale: admissible le of pair Ceiling multiscale
-- statement:
--   **Multi-scale transfer**: a pair ceiling `|X − Y| ≤ C |X + Y|^λ` for all pairs of finite
--   sets of integers implies that every admissible exponent is at most `2 − 1/λ`.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/ThetaMultiScaleCore.lean#L219-L235
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/ThetaMultiScaleCore.lean#L219-L235

module
public import Mathlib
public import Definitions.hex_c1.hex_04.Def_SumDifference_ThetaLocalization
public import Definitions.hex_8d.hex_b3.Def_SumDifference_ThetaMultiScaleCore
set_option autoImplicit true
@[expose] public section
public section
open Finset Pointwise
open SumsDifferences
open SumsDifferences.MultiScale

theorem SumsDifferences.MultiScale.admissible_le_of_pairCeiling_multiscale {θ lam C : ℝ} (hlam : 1 ≤ lam) (hC : 0 < C)
    (hpair : ∀ X Y : Finset ℤ, (#(X - Y) : ℝ) ≤ C * (#(X + Y) : ℝ) ^ lam)
    (h : Admissible θ) : θ ≤ 2 - 1 / lam := by sorry
