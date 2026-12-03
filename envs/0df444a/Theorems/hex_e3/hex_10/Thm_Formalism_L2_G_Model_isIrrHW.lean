-- Prove2me | Theorems.hex_e3.hex_10.Thm_Formalism_L2_G_Model_isIrrHW
-- name    : Formalism.L2.G.Model.isIrrHW
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T17:16:05.413325+00:00
-- url     : https://prove2.me/theorems/e310ed9c-0429-5b30-9a96-dc2e20614c15
-- title:
--   Model: is Irr HW
-- statement:
--   The Model construction uses the is Irr HW property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/SpanTopOf.lean#L213-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/SpanTopOf.lean#L213-L217

import Definitions.hex_ed.hex_02.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_SwRowGenMonomial
import Definitions.hex_e4.hex_c8.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_ElementaryDivisorBasis
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_51.hex_0f.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_SpanTopOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility
variable (K : Type) [Field K] (k : ℕ) (ν : Fin k → ℕ)
variable {K k ν}
variable (K k ν)
variable {K k ν}

theorem Formalism.L2.G.Model.isIrrHW [CharZero K] (hν : Antitone ν) :
    IsIrrHW (EV K k ν) (fun a => (ν a : ℤ)) (hwV K k ν hν) := by sorry
