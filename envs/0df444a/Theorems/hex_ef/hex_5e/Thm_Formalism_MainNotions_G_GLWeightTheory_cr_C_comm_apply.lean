-- Prove2me | Theorems.hex_ef.hex_5e.Thm_Formalism_MainNotions_G_GLWeightTheory_cr_C_comm_apply
-- name    : Formalism.MainNotions.G.GLWeightTheory.cr_C_comm_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:29:42.839932+00:00
-- url     : https://prove2.me/theorems/ef5e35c3-b068-5f90-a4bb-360d11402e71
-- title:
--   GLWeight Theory: cr C comm apply
-- statement:
--   The GLWeight Theory construction uses the cr C comm apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/CrCCommApply.lean#L49-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/CrCCommApply.lean#L49-L52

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

theorem Formalism.MainNotions.G.GLWeightTheory.cr_C_comm_apply (E : GLOps n K V) (hR : SatisfiesGLRelations E) (c d : Fin n) (x : V) :
    cr_C E (E c d x) = E c d (cr_C E x) := by sorry
