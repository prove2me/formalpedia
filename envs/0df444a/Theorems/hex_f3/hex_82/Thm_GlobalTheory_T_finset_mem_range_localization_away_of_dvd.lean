-- Prove2me | Theorems.hex_f3.hex_82.Thm_GlobalTheory_T_finset_mem_range_localization_away_of_dvd
-- name    : GlobalTheory.T.finset_mem_range_localization_away_of_dvd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:22:00.216398+00:00
-- url     : https://prove2.me/theorems/f382fb05-8a84-49f3-b9bb-027ef5a69088
-- title:
--   T: finset mem range localization away of dvd
-- statement:
--   The T construction uses the finset mem range localization away of dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinsetMemRangeLocalizationAwayOfDvdStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinsetMemRangeLocalizationAwayOfDvdStatement.lean#L5-L6

import Mathlib
import Definitions.hex_c5.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsetMemRangeLocalizationAwayOfDvd
import Mathlib
import Definitions.hex_67.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsetMemRangeLocalizationAwayOfDvdStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finset_mem_range_localization_away_of_dvd : ∀ (R : Type) [CommRing R] (𝔭 : Ideal R) [𝔭.IsPrime] (F : Finset (Localization.AtPrime 𝔭)), ∃ s ∉ 𝔭, ∀ (c : R), s ∣ c → ∀ κ : Localization.Away c →+* Localization.AtPrime 𝔭, κ.comp (algebraMap R (Localization.Away c)) = algebraMap R (Localization.AtPrime 𝔭) → ∀ x ∈ F, x ∈ κ.range := by sorry
