-- Prove2me | Theorems.hex_fb.hex_8b.Thm_Formalism_MainNotions_G_GLWeightTheory_weightSpace_independent
-- name    : Formalism.MainNotions.G.GLWeightTheory.weightSpace_independent
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:34:04.457669+00:00
-- url     : https://prove2.me/theorems/fb8bee82-9581-53e0-9ff0-fd6cf418dbd2
-- title:
--   GLWeight Theory: weight Space independent
-- statement:
--   The GLWeight Theory construction uses the weight Space independent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/WeightComponentsMemInvariant.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/WeightComponentsMemInvariant.lean#L19-L23

import Definitions.hex_c1.hex_f7.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ContravariantOrthogonalityHolds
import Definitions.hex_84.hex_0f.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_WeightComponentsMemInvariant
import Definitions.hex_ad.hex_de.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightComponentsMemInvariant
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

theorem Formalism.MainNotions.G.GLWeightTheory.weightSpace_independent [CharZero K] (E : GLOps n K V) : iSupIndep (weightSp E) := by sorry
