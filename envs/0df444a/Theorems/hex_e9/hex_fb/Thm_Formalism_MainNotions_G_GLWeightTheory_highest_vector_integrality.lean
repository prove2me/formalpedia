-- Prove2me | Theorems.hex_e9.hex_fb.Thm_Formalism_MainNotions_G_GLWeightTheory_highest_vector_integrality
-- name    : Formalism.MainNotions.G.GLWeightTheory.highest_vector_integrality
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:37:14.11413+00:00
-- url     : https://prove2.me/theorems/e9fbf5fe-fbd6-5b82-a695-65417d64b8d6
-- title:
--   GLWeight Theory: highest vector integrality
-- statement:
--   The GLWeight Theory construction uses the highest vector integrality property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/LoweringSpanHighestComponentIntegral.lean#L97-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/LoweringSpanHighestComponentIntegral.lean#L97-L100

import Definitions.hex_29.hex_7e.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_LoweringSpanLowerDividedPowerMem
import Definitions.hex_6e.hex_39.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_LoweringSpanHighestComponentIntegral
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

theorem Formalism.MainNotions.G.GLWeightTheory.highest_vector_integrality : HighestWeightVectorIntegrality := by sorry
