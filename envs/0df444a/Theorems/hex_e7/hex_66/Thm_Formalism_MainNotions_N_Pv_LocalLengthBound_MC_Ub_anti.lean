-- Prove2me | Theorems.hex_e7.hex_66.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_MC_Ub_anti
-- name    : Formalism.MainNotions.N.Pv.LocalLengthBound.MC.Ub_anti
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:30:17.897179+00:00
-- url     : https://prove2.me/theorems/e766bb20-b14d-4ea0-a57e-43117db85809
-- title:
--   MC: Ub anti
-- statement:
--   The MC construction uses the Ub anti property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/IndepOfSpan.lean#L30-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/IndepOfSpan.lean#L30-L32

import Mathlib
import Definitions.hex_81.hex_36.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_SmulSAddLeft
import Definitions.hex_51.hex_7f.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_IndepOfSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound Formalism.MainNotions.N.Pv.LocalLengthBound.MC
open Module Formalism.MainNotions.N.Pv.LocalLengthBound.Ser
variable {LL : Type} [Field LL] {E : Type} [AddCommGroup E] [Module LL E]

theorem Formalism.MainNotions.N.Pv.LocalLengthBound.MC.Ub_anti {r : ℕ} (Fil : ℤ → Submodule LL E) (e : Fin r → ℤ → E) {j j' : ℤ} (h : j ≤ j') :
    Ub Fil e j' ≤ Ub Fil e j := by sorry
