-- Prove2me | Theorems.hex_e1.hex_bd.Thm_GlobalTheory_localization_away_injective_of_dvd
-- name    : GlobalTheory.localization_away_injective_of_dvd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:33:33.633997+00:00
-- url     : https://prove2.me/theorems/e1bdc250-9174-4f31-b6e1-e930afd7bb31
-- title:
--   Global Theory: localization away injective of dvd
-- statement:
--   The Global Theory construction uses the localization away injective of dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalizationAwayInjectiveAtPrimeOfDvd.lean#L5-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalizationAwayInjectiveAtPrimeOfDvd.lean#L5-L60

import Mathlib
import Definitions.hex_06.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalizationAwayInjectiveAtPrimeOfDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.localization_away_injective_of_dvd (R : Type) [CommRing R] [IsNoetherianRing R] (𝔭 : Ideal R) [𝔭.IsPrime] :
    ∃ t ∉ 𝔭, ∀ (c : R), t ∣ c → ∀ κ : Localization.Away c →+* Localization.AtPrime 𝔭,
      κ.comp (algebraMap R (Localization.Away c)) = algebraMap R (Localization.AtPrime 𝔭) →
      Function.Injective κ := by sorry
