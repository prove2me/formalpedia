-- Prove2me | Theorems.hex_f9.hex_bf.Thm_Formalism_MainNotions_G_GLWeightTheory_contravariant_orthogonality_holds
-- name    : Formalism.MainNotions.G.GLWeightTheory.contravariant_orthogonality_holds
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:19:57.282271+00:00
-- url     : https://prove2.me/theorems/f9bf77bf-b1de-5cb3-9bc6-e0516c383227
-- title:
--   GLWeight Theory: contravariant orthogonality holds
-- statement:
--   The GLWeight Theory construction uses the contravariant orthogonality holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/ContravariantOrthogonalityHolds.lean#L110-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/ContravariantOrthogonalityHolds.lean#L110-L130

import Definitions.hex_e1.hex_e8.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MemWeightSpaceIffDiagonalRep
import Definitions.hex_19.hex_2e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_HwvLoweringSpanLower
import Definitions.hex_e2.hex_5f.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IsotypicStableOperator
import Definitions.hex_c1.hex_f7.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ContravariantOrthogonalityHolds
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
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem Formalism.MainNotions.G.GLWeightTheory.contravariant_orthogonality_holds : ContravariantIsotypicOrthogonal := by sorry
