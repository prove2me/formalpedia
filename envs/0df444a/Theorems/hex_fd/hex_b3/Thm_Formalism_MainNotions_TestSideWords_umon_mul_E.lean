-- Prove2me | Theorems.hex_fd.hex_b3.Thm_Formalism_MainNotions_TestSideWords_umon_mul_E
-- name    : Formalism.MainNotions.TestSideWords.umon_mul_E
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T07:01:12.644658+00:00
-- url     : https://prove2.me/theorems/fdb39fce-b80d-5ac7-965c-2bc81c290a45
-- title:
--   Test Side Words: umon mul E
-- statement:
--   The Test Side Words construction uses the umon mul E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TwistedSubstitution/CommPresIsoSub.lean#L25-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TwistedSubstitution/CommPresIsoSub.lean#L25-L26

import Definitions.hex_aa.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_PlaneCoeff
import Definitions.hex_c3.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_CommPresIsoSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.G
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (E : GLOps n K V)

theorem Formalism.MainNotions.TestSideWords.umon_mul_E (u : Module.End K V) (hu : u ∈ Umon E) (a b : Fin n) : E a b * u ∈ Umon E := by sorry
