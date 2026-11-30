-- Prove2me | Theorems.hex_f5.hex_e0.Thm_Formalism_MainNotions_G_GLWeightTheory_cr_C_stable
-- name    : Formalism.MainNotions.G.GLWeightTheory.cr_C_stable
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:35:55.863832+00:00
-- url     : https://prove2.me/theorems/f5e04234-cd2f-5f0b-9a22-8eb8cb6fddef
-- title:
--   GLWeight Theory: cr C stable
-- statement:
--   The GLWeight Theory construction uses the cr C stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/CrCCommApply.lean#L100-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/CrCCommApply.lean#L100-L103

import Definitions.hex_1c.hex_67.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_CrRootMem
import Definitions.hex_b8.hex_bb.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_FirstStatementB
import Definitions.hex_d2.hex_ee.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_CrCCommApply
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

theorem Formalism.MainNotions.G.GLWeightTheory.cr_C_stable (E : GLOps n K V) (W : Submodule K V) (hW : IsStableUnderOperators E W) (x : V) (hx : x ∈ W) :
    cr_C E x ∈ W := by sorry
