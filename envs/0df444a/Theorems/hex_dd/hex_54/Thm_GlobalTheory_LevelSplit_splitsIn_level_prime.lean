-- Prove2me | Theorems.hex_dd.hex_54.Thm_GlobalTheory_LevelSplit_splitsIn_level_prime
-- name    : GlobalTheory.LevelSplit.splitsIn_level_prime
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:44:38.150484+00:00
-- url     : https://prove2.me/theorems/dd54fc4f-266e-5e9d-aebc-b5064d2fe456
-- title:
--   Level Split: splits In level prime
-- statement:
--   The Level Split construction uses the splits In level prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/SplitsInLevelPrime.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/SplitsInLevelPrime.lean#L9-L10

import Mathlib
import Definitions.hex_69.hex_17.Def_Development_AbelianVarietyTheory_Definitions_Jets_ExistsSecTieFOfTies
import Definitions.hex_3a.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HalfPrincipalAndSplit
import Definitions.hex_9b.hex_66.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SplitsInLevelPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions
open GlobalTheory.PtTie
open GlobalTheory GlobalTheory.LevelSplit

theorem GlobalTheory.LevelSplit.splitsIn_level_prime : ∀ (D : D7) (i : Fin 2), SplitsIn D.host.E (D.host.g i) := by sorry
