-- Prove2me | Theorems.hex_e9.hex_8f.Thm_GlobalTheory_T_exists_choose_small_padicVal_ax_induction
-- name    : GlobalTheory.T.exists_choose_small_padicVal_ax_induction
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:19:58.923987+00:00
-- url     : https://prove2.me/theorems/e98fbfc7-c4c5-44e3-bf04-565f3fcac3a6
-- title:
--   T: exists choose small padic Val ax induction
-- statement:
--   The T construction uses the exists choose small padic Val ax induction property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsChooseSmallPadicValAxInductionStatement.lean#L5-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsChooseSmallPadicValAxInductionStatement.lean#L5-L7

import Mathlib
import Definitions.hex_72.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsChooseSmallPadicValAxInduction
import Mathlib
import Definitions.hex_d6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsChooseSmallPadicValAxInductionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_choose_small_padicVal_ax_induction : ∀ (p : ℕ), p.Prime → ∀ N : ℕ, 2 ≤ N → ∃ j e : ℕ, 0 < j ∧ j < N ∧ ¬ p ^ (e + 1) ∣ N.choose j ∧
  (e : ℚ) / ((N - j : ℕ) : ℚ) + (p : ℚ) / ((p : ℚ) - 1) ^ 2 * (1 - 1 / (p : ℚ) ^ Nat.log p (N - j)) ≤ (p : ℚ) / ((p : ℚ) - 1) ^ 2 * (1 - 1 / (p : ℚ) ^ Nat.log p N) := by sorry
