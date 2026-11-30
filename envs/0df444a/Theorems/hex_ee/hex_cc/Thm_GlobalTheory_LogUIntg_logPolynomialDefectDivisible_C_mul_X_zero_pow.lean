-- Prove2me | Theorems.hex_ee.hex_cc.Thm_GlobalTheory_LogUIntg_logPolynomialDefectDivisible_C_mul_X_zero_pow
-- name    : GlobalTheory.LogUIntg.logPolynomialDefectDivisible_C_mul_X_zero_pow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:05:38.999867+00:00
-- url     : https://prove2.me/theorems/eeccd029-4892-44bd-a5c2-8ca1f627161a
-- title:
--   Log UIntg: log Polynomial Defect Divisible C mul X zero pow
-- statement:
--   The Log UIntg construction uses the log Polynomial Defect Divisible C mul X zero pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FactorialTruncatedLogAdditivityDefectCoeffDvd.lean#L115-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FactorialTruncatedLogAdditivityDefectCoeffDvd.lean#L115-L119

import Mathlib
import Definitions.hex_11.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AevalLogDefect
import Definitions.hex_5a.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FactorialTruncatedLogAdditivityDefectCoeffDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LogU MvPolynomial Finset
open GlobalTheory GlobalTheory.LogUIntg

theorem GlobalTheory.LogUIntg.logPolynomialDefectDivisible_C_mul_X_zero_pow (n K : ℕ) (hK1 : 1 ≤ K) (hKn : K ≤ n) :
    Good n (C ((n.factorial / K : ℕ) : ℤ) * (X 0 : MvPolynomial (Fin 2) ℤ) ^ K) := by sorry
