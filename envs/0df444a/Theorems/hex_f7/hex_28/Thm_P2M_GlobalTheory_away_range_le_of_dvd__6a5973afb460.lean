-- Prove2me | Theorems.hex_f7.hex_28.Thm_P2M_GlobalTheory_away_range_le_of_dvd__6a5973afb460
-- name    : P2M_GlobalTheory_away_range_le_of_dvd__6a5973afb460
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:40:22.78639+00:00
-- url     : https://prove2.me/theorems/f72876cd-1643-4552-a3b2-3803dede7b26
-- title:
--   P2 M Global Theory away range le of dvd  6a5973afb460: P2 M Global Theory away range le of dvd  6a5973afb460
-- statement:
--   The P2 M Global Theory away range le of dvd  6a5973afb460 construction uses the P2 M Global Theory away range le of dvd  6a5973afb460 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalizationAwayRangeLeOfDvdOfComp.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalizationAwayRangeLeOfDvdOfComp.lean#L21-L22

import Mathlib
import Definitions.hex_a7.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalizationAwayRangeLeOfDvdOfComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem P2M_GlobalTheory_away_range_le_of_dvd__6a5973afb460 : ∀ (R : Type) [CommRing R] (P : Type) [CommRing P] (g : R →+* P) (c c' : R), c ∣ c' → ∀ (κ : Localization.Away c →+* P) (κ' : Localization.Away c' →+* P), κ.comp (algebraMap R (Localization.Away c)) = g → κ'.comp (algebraMap R (Localization.Away c')) = g → κ.range ≤ κ'.range := by sorry

alias «GlobalTheory».«away_range_le_of_dvd'» := P2M_GlobalTheory_away_range_le_of_dvd__6a5973afb460
