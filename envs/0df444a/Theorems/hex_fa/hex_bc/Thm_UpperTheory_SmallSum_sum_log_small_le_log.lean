-- Prove2me | Theorems.hex_fa.hex_bc.Thm_UpperTheory_SmallSum_sum_log_small_le_log
-- name    : UpperTheory.SmallSum.sum_log_small_le_log
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:16:17.618821+00:00
-- url     : https://prove2.me/theorems/fabc0b88-805f-454b-aa19-8f4f5ccc42cb
-- title:
--   Small Sum: sum log small le log
-- statement:
--   The Small Sum construction uses the sum log small le log property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/SmallSum.lean#L41-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/SmallSum.lean#L41-L56

import Mathlib
import Definitions.hex_c0.hex_d0.Def_Development_AutomorphicArithmetic_CyclotomicBounds_SmallSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.SmallSum
open Finset

theorem UpperTheory.SmallSum.sum_log_small_le_log {Q n : ℕ} {x C : ℝ} (hQ : Q ≠ 0) (hQn : Q ≤ n ^ 2) (hx : 0 < x) (hn : (n : ℝ) ≤ x ^ C)
    (T : Finset ℕ) (hT : ∀ l ∈ T, l ∈ Q.primeFactors ∨ l = 3) :
    ∑ l ∈ T, Real.log l ≤ 2 * C * Real.log x + 2 := by sorry
