-- Prove2me | Theorems.hex_e3.hex_cf.Thm_Formalism_MainNotions_G_GLWeightTheory_restriction_is_representation
-- name    : Formalism.MainNotions.G.GLWeightTheory.restriction_is_representation
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:32:32.402205+00:00
-- url     : https://prove2.me/theorems/e3cf7e1d-5eb8-5657-9251-6c780e000b96
-- title:
--   GLWeight Theory: restriction is representation
-- statement:
--   The GLWeight Theory construction uses the restriction is representation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/WeightProjectionDiagonalApplyEqSmul.lean#L124-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/WeightProjectionDiagonalApplyEqSmul.lean#L124-L126

import Definitions.hex_64.hex_4e.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightSpaceEqBotOutsideSupport
import Definitions.hex_40.hex_3a.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightProjectionDiagonalApplyEqSmul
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

theorem Formalism.MainNotions.G.GLWeightTheory.restriction_is_representation : RestrictionIsRepresentation := by sorry
