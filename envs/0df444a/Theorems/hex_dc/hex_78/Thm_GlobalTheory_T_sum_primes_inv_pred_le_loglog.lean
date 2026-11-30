-- Prove2me | Theorems.hex_dc.hex_78.Thm_GlobalTheory_T_sum_primes_inv_pred_le_loglog
-- name    : GlobalTheory.T.sum_primes_inv_pred_le_loglog
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:36:36.593214+00:00
-- url     : https://prove2.me/theorems/dc784a3b-287d-43c8-a40c-9cfa24a53789
-- title:
--   T: sum primes inv pred le loglog
-- statement:
--   The T construction uses the sum primes inv pred le loglog property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumPrimesInvPredLeLoglogStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumPrimesInvPredLeLoglogStatement.lean#L5-L6

import Mathlib
import Definitions.hex_fb.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumPrimesInvPredLeLoglog
import Mathlib
import Definitions.hex_55.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumPrimesInvPredLeLoglogStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.sum_primes_inv_pred_le_loglog : ∀ y : ℕ, 3 ≤ y → ∑ p ∈ (Finset.range (y + 1)).filter Nat.Prime, 1 / ((p : ℝ) - 1) ≤ 7 * Real.log (Real.log y) + 6 := by sorry
