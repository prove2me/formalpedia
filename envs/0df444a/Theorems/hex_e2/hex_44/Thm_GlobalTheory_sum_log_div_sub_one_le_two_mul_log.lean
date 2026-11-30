-- Prove2me | Theorems.hex_e2.hex_44.Thm_GlobalTheory_sum_log_div_sub_one_le_two_mul_log
-- name    : GlobalTheory.sum_log_div_sub_one_le_two_mul_log
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:41:40.038134+00:00
-- url     : https://prove2.me/theorems/e244e914-a189-544d-a441-7c49ea5dc227
-- title:
--   Global Theory: sum log div sub one le two mul log
-- statement:
--   The Global Theory construction uses the sum log div sub one le two mul log property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumLogDivSubOneLeThreeMulLogAddOne.lean#L41-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumLogDivSubOneLeThreeMulLogAddOne.lean#L41-L74

import Mathlib
import Definitions.hex_dc.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumLogDivSubOneLeThreeMulLogAddOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open GlobalTheory

theorem GlobalTheory.sum_log_div_sub_one_le_two_mul_log {B : ℕ} (hB : 2 ≤ B) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≤ B) :
    ∑ p ∈ S, Real.log p / ((p : ℝ) - 1) ≤ 2 * Real.log B := by sorry
