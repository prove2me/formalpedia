-- Prove2me | Theorems.hex_f5.hex_ba.Thm_GlobalTheory_DieudonneTest_setting_inhabited
-- name    : GlobalTheory.DieudonneTest.setting_inhabited
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:27:58.324815+00:00
-- url     : https://prove2.me/theorems/f5ba1d32-061e-5713-908a-a0b4b222617a
-- title:
--   Dieudonne Test: setting inhabited
-- statement:
--   The Dieudonne Test construction uses the setting inhabited property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/SettingInhabited.lean#L12-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/SettingInhabited.lean#L12-L19

import Mathlib
import Definitions.hex_57.hex_10.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__InjectiveOfSmulMemRange_2dd4f395430d1cd0
import Definitions.hex_1d.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SettingInhabited_bf38ba281c486211
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open WittVector Ideal CategoryTheory Opposite Function
open GlobalTheory GlobalTheory.DieudonneTest
open PDivGroup Sandwich Dieudonne

theorem GlobalTheory.DieudonneTest.setting_inhabited (p : ℕ) [Fact p.Prime] :
    ∃ (C : Type) (_ : Field C) (_ : IsAlgClosed C) (_ : CharZero C) (v : Valuation C NNReal)
      (O : Type) (_ : CommRing O) (_ : Algebra O C) (_ : v.Integers O)
      (_ : Fact ¬IsUnit (p : O)) (_ : IsAdicComplete (span {(p : O)}) O) (ε : PreTilt O p),
      IsPrimitiveRoot (root ε).untilt p := by sorry
