-- Prove2me | Theorems.hex_e3.hex_a4.Thm_GlobalTheory_PrimeLogSum_sum_log_div_pred_le_real
-- name    : GlobalTheory.PrimeLogSum.sum_log_div_pred_le_real
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:08:23.320476+00:00
-- url     : https://prove2.me/theorems/e3a42445-7bf0-4fe9-a737-0d1addf34eb3
-- title:
--   Prime Log Sum: sum log div pred le real
-- statement:
--   The Prime Log Sum construction uses the sum log div pred le real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumLogDivPredLeReal.lean#L12-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumLogDivPredLeReal.lean#L12-L23

import Mathlib
import Definitions.hex_93.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SumPrimeLogDivPredLeLogAdd
import Definitions.hex_a0.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumLogDivPredLeReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators Matrix
open Polynomial
open GlobalTheory GlobalTheory.PrimeLogSum
open scoped BigOperators Matrix
open Polynomial

theorem GlobalTheory.PrimeLogSum.sum_log_div_pred_le_real : ∀ (B : ℝ), 1 ≤ B →
    ∑ p ∈ (Finset.range (⌊B⌋₊ + 1)).filter Nat.Prime, Real.log p / ((p : ℝ) - 1)
      ≤ Real.log B + 3 := by sorry
