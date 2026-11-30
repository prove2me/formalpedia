-- Prove2me | Theorems.hex_fa.hex_d9.Thm_Formalism_MainNotions_G_GLWeightTheory_linf_lemma_without_projector
-- name    : Formalism.MainNotions.G.GLWeightTheory.linf_lemma_without_projector
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:37:58.521794+00:00
-- url     : https://prove2.me/theorems/fad99611-5929-55b5-b85b-3c551f134bba
-- title:
--   GLWeight Theory: linf lemma without projector
-- statement:
--   The GLWeight Theory construction uses the linf lemma without projector property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/DenominatorLemmaWithoutProjector.lean#L67-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/DenominatorLemmaWithoutProjector.lean#L67-L73

import Definitions.hex_16.hex_20.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_InvariantProjectionDenominatorBound
import Definitions.hex_5c.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_CommutatorTripleProductLeibniz
import Definitions.hex_5f.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_CasimirPowerScaledInsertDividedPower
import Definitions.hex_52.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightDifferenceLeEllOfRep
import Definitions.hex_28.hex_58.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DenominatorLemmaWithoutProjector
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

theorem Formalism.MainNotions.G.GLWeightTheory.linf_lemma_without_projector (D : Formalism.BasicNotions.D7) (h2 : adm2 D) : InvariantDenominatorLinftyBound := by sorry
