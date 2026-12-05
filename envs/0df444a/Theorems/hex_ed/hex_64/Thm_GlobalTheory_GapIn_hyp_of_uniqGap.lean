-- Prove2me | Theorems.hex_ed.hex_64.Thm_GlobalTheory_GapIn_hyp_of_uniqGap
-- name    : GlobalTheory.GapIn.hyp_of_uniqGap
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T15:33:05.848411+00:00
-- url     : https://prove2.me/theorems/ed64523f-50be-5328-b338-900c4c5f446e
-- title:
--   Gap In: hyp of uniq Gap
-- statement:
--   The Gap In construction uses the hyp of uniq Gap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HypOfUniqGap.lean#L9-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HypOfUniqGap.lean#L9-L11

import Mathlib
import Definitions.hex_84.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_UniqGapOfUniq
import Definitions.hex_52.hex_60.Def_CompanionTheory_AutomorphicTheory_PieriRules_InfinitesimalCharacterDiscreteSeries
import Definitions.hex_8c.hex_0e.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_ZuckermanFunctors_ZuckermanGapSmall
import Definitions.hex_a9.hex_49.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_WeightedGaugeFactors_FactsFD
import Definitions.hex_ac.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HypOfUniqGap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.GapIn

theorem GlobalTheory.GapIn.hyp_of_uniqGap : GlobalTheory.GapIn.UniqGap → GlobalTheory.GapIn.Hyp := by sorry
