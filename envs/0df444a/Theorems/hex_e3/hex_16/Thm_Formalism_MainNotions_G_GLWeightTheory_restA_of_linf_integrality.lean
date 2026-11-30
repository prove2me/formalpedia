-- Prove2me | Theorems.hex_e3.hex_16.Thm_Formalism_MainNotions_G_GLWeightTheory_restA_of_linf_integrality
-- name    : Formalism.MainNotions.G.GLWeightTheory.restA_of_linf_integrality
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:53:16.26277+00:00
-- url     : https://prove2.me/theorems/e3165c12-b5d0-5267-85e0-b351f1fe6e7e
-- title:
--   GLWeight Theory: rest A of linf integrality
-- statement:
--   The GLWeight Theory construction uses the rest A of linf integrality property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/LinfAdjointLeEllWtHighest.lean#L51-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/LinfAdjointLeEllWtHighest.lean#L51-L87

import Definitions.hex_6e.hex_39.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_LoweringSpanHighestComponentIntegral
import Definitions.hex_1f.hex_7a.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_InvariantDenominatorLinftyBound
import Definitions.hex_00.hex_0e.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_LinfAdjointLeEllWtHighest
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

theorem Formalism.MainNotions.G.GLWeightTheory.restA_of_linf_integrality (D : Formalism.BasicNotions.D7) (h2 : adm2 D) (h : InvariantDenominatorLinftyBound) (hK : HighestWeightVectorIntegrality) : LatticeNablaDeltaBound := by sorry
