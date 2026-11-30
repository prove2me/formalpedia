-- Prove2me | Theorems.hex_dd.hex_cd.Thm_GlobalTheory_T_frobenius_strictLower_comparison_near_identity
-- name    : GlobalTheory.T.frobenius_strictLower_comparison_near_identity
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:24:55.090715+00:00
-- url     : https://prove2.me/theorems/ddcda506-bacc-4a6e-8c52-8ae0e195ede9
-- title:
--   T: frobenius strict Lower comparison near identity
-- statement:
--   The T construction uses the frobenius strict Lower comparison near identity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusStrictLowerComparisonNearIdentityStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusStrictLowerComparisonNearIdentityStatement.lean#L6-L7

import Mathlib
import Definitions.hex_cf.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusStrictLowerComparisonNearIdentity
import Mathlib
import Definitions.hex_be.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusStrictLowerComparisonNearIdentityStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.frobenius_strictLower_comparison_near_identity : ∀ (r : ℕ) (g n b B W H : Matrix (Fin r) (Fin r) ℂ) (δ : ℝ), 0 ≤ δ → (r : ℝ) * δ ≤ 1 / 100 → (∀ a c : Fin r, a < c → n a c = 0) → (∀ a : Fin r, n a a = 1) → (∀ a c : Fin r, c < a → ‖n a c‖ ≤ δ) → (∀ a c : Fin r, c < a → b a c = 0) → (∀ a : Fin r, |‖b a a‖ ^ 2 - 1| ≤ 6 * δ) → (∀ a c : Fin r, a < c → ‖b a c‖ ≤ 6 * δ) → (∀ a c : Fin r, c < a → B a c = 0) → (∀ a c : Fin r, a ≤ c → W a c = 0) → (∀ a c : Fin r, a ≤ c → H a c = 0) → g * n = b → g * W = H * b + B → ∑ a, ∑ c, ‖W a c‖ ^ 2 ≤ 2 * ∑ a, ∑ c, ‖H a c‖ ^ 2 := by sorry
