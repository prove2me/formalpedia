-- Prove2me | Theorems.hex_f4.hex_b0.Thm_GlobalTheory_padicInt_toZModPow_not_dvd_mul
-- name    : GlobalTheory.padicInt_toZModPow_not_dvd_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:34:37.137393+00:00
-- url     : https://prove2.me/theorems/f4b02756-7490-45af-b686-fab61e657af6
-- title:
--   Global Theory: padic Int to ZMod Pow not dvd mul
-- statement:
--   The Global Theory construction uses the padic Int to ZMod Pow not dvd mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PadicIntExistsLevelNotDvdMulLift.lean#L5-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PadicIntExistsLevelNotDvdMulLift.lean#L5-L34

import Mathlib
import Definitions.hex_35.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicIntExistsLevelNotDvdMulLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.padicInt_toZModPow_not_dvd_mul :
    ∀ (l : ℕ) [Fact l.Prime] (c : ℤ_[l]), c ≠ 0 → ∀ e : ℕ, 0 < e →
      ∃ N : ℕ, ∀ m : ℤ, PadicInt.toZModPow N c = (m : ZMod (l ^ N)) →
        ¬ ((l : ℤ) ^ N ∣ e * m) := by sorry
