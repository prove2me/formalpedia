-- Prove2me | Theorems.hex_fa.hex_4e.Thm_Formalism_MainNotions_G_GLWeightTheory_complete_reducibility_of_semisimple
-- name    : Formalism.MainNotions.G.GLWeightTheory.complete_reducibility_of_semisimple
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:42:53.986711+00:00
-- url     : https://prove2.me/theorems/fa4e70fa-4f76-49a2-b41b-924454f764ee
-- title:
--   GLWeight Theory: complete reducibility of semisimple
-- statement:
--   The GLWeight Theory construction uses the complete reducibility of semisimple property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/ExistsHighestWeightVectorFindim.lean#L276-L288
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/ExistsHighestWeightVectorFindim.lean#L276-L288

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

theorem Formalism.MainNotions.G.GLWeightTheory.complete_reducibility_of_semisimple (D : Formalism.BasicNotions.D7) (h2 : adm2 D) : CompleteReducibilityIsotypic := by sorry
