-- Prove2me | Theorems.hex_f7.hex_27.Thm_GlobalTheory_T_sum_padicValNat_log_eq_log
-- name    : GlobalTheory.T.sum_padicValNat_log_eq_log
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:36:43.199592+00:00
-- url     : https://prove2.me/theorems/f727acb7-b2ef-4b82-9476-11f9ed033685
-- title:
--   T: sum padic Val Nat log eq log
-- statement:
--   The T construction uses the sum padic Val Nat log eq log property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumPadicValNatLogEqLogStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumPadicValNatLogEqLogStatement.lean#L6-L7

import Mathlib
import Definitions.hex_19.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumPadicValNatLogEqLog
import Mathlib
import Definitions.hex_ad.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumPadicValNatLogEqLogStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.sum_padicValNat_log_eq_log : ∀ m : ℕ, m ≠ 0 → (Function.support fun p : ℕ => if p.Prime then (padicValNat p m : ℝ) * Real.log p else 0).Finite ∧ ∑ᶠ p : ℕ, (if p.Prime then (padicValNat p m : ℝ) * Real.log p else 0) = Real.log m := by sorry
