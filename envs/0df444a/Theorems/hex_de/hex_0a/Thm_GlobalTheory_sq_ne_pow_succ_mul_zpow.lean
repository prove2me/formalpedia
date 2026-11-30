-- Prove2me | Theorems.hex_de.hex_0a.Thm_GlobalTheory_sq_ne_pow_succ_mul_zpow
-- name    : GlobalTheory.sq_ne_pow_succ_mul_zpow
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:41:14.542568+00:00
-- url     : https://prove2.me/theorems/de0a2732-99f7-4820-9b2a-f64393b4ecba
-- title:
--   Global Theory: sq ne pow succ mul zpow
-- statement:
--   The Global Theory construction uses the sq ne pow succ mul zpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SmoothingIntegersTwoCharacters.lean#L18-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SmoothingIntegersTwoCharacters.lean#L18-L37

import Mathlib
import Definitions.hex_c1.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothingIntegersTwoCharacters
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.sq_ne_pow_succ_mul_zpow {p e : ℕ} (hp : 1 < p) (he : 1 ≤ e) {x : ℂ} (hx : ‖x‖ = 1)
    (hx1 : x ≠ 1) {n : ℤ} (hn : n = 1 ∨ n = -1) :
    (p : ℂ) ^ 2 ≠ (p : ℂ) ^ (e + 1) * x ^ n := by sorry
