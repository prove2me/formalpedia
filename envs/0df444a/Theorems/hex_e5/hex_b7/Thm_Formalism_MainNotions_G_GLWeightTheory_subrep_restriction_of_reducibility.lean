-- Prove2me | Theorems.hex_e5.hex_b7.Thm_Formalism_MainNotions_G_GLWeightTheory_subrep_restriction_of_reducibility
-- name    : Formalism.MainNotions.G.GLWeightTheory.subrep_restriction_of_reducibility
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:41:53.43881+00:00
-- url     : https://prove2.me/theorems/e5b78836-6907-582d-850c-26a6ae27cdd7
-- title:
--   GLWeight Theory: subrep restriction of reducibility
-- statement:
--   The GLWeight Theory construction uses the subrep restriction of reducibility property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/ExistsHighestWeightVectorFindim.lean#L290-L338
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/ExistsHighestWeightVectorFindim.lean#L290-L338

import Definitions.hex_ad.hex_de.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightComponentsMemInvariant
import Definitions.hex_20.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_HighestWeightDominantHolds
import Definitions.hex_e7.hex_71.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ExistsHighestWeightVectorFindim
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees

theorem Formalism.MainNotions.G.GLWeightTheory.subrep_restriction_of_reducibility (hCR : CompleteReducibilityIsotypic) : SubrepRestrictionRep := by sorry
