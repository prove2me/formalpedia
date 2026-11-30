-- Prove2me | Theorems.hex_dd.hex_aa.Thm_GlobalTheory_T_padicInt_exists_level_not_dvd_mul_lift
-- name    : GlobalTheory.T.padicInt_exists_level_not_dvd_mul_lift
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:33:36.617512+00:00
-- url     : https://prove2.me/theorems/ddaa170a-a4ed-4dfe-b8c8-0ae30fd7c450
-- title:
--   T: padic Int exists level not dvd mul lift
-- statement:
--   The T construction uses the padic Int exists level not dvd mul lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PadicIntExistsLevelNotDvdMulLiftStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PadicIntExistsLevelNotDvdMulLiftStatement.lean#L5-L6

import Mathlib
import Definitions.hex_35.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicIntExistsLevelNotDvdMulLift
import Mathlib
import Definitions.hex_0f.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicIntExistsLevelNotDvdMulLiftStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.padicInt_exists_level_not_dvd_mul_lift : ∀ (l : ℕ) [Fact l.Prime] (c : ℤ_[l]), c ≠ 0 → ∀ e : ℕ, 0 < e → ∃ N : ℕ, ∀ m : ℤ, PadicInt.toZModPow N c = (m : ZMod (l ^ N)) → ¬ ((l : ℤ) ^ N ∣ e * m) := by sorry
