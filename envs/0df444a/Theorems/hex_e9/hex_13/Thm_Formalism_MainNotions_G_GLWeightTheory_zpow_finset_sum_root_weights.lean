-- Prove2me | Theorems.hex_e9.hex_13.Thm_Formalism_MainNotions_G_GLWeightTheory_zpow_finset_sum_root_weights
-- name    : Formalism.MainNotions.G.GLWeightTheory.zpow_finset_sum_root_weights
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:39:04.843164+00:00
-- url     : https://prove2.me/theorems/e9133d28-56ea-53a5-b9c2-1e706cb4d284
-- title:
--   GLWeight Theory: zpow finset sum root weights
-- statement:
--   The GLWeight Theory construction uses the zpow finset sum root weights property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/SpecialiseGenericMatrixInverse.lean#L11-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/SpecialiseGenericMatrixInverse.lean#L11-L16

import Definitions.hex_d6.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_GeneratedModuleWeightLemmaOfInterfaces
import Definitions.hex_63.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_SpecialiseGenericMatrixInverse
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees

theorem Formalism.MainNotions.G.GLWeightTheory.zpow_finset_sum_root_weights {G α : Type*} [CommGroup G] (u : G) (s : Finset α) (f : α → ℤ) :
    u ^ (∑ i ∈ s, f i) = ∏ i ∈ s, u ^ f i := by sorry
