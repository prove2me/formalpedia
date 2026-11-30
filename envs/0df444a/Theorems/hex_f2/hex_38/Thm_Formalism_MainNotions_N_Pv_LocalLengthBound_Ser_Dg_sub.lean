-- Prove2me | Theorems.hex_f2.hex_38.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Ser_Dg_sub
-- name    : Formalism.MainNotions.N.Pv.LocalLengthBound.Ser.Dg_sub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:35:19.15425+00:00
-- url     : https://prove2.me/theorems/f23867ad-b750-5c1b-8bfd-80726eddc528
-- title:
--   Ser: Dg sub
-- statement:
--   The Ser construction uses the Dg sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/SmulSAddLeft.lean#L200-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/SmulSAddLeft.lean#L200-L204

import Mathlib
import Definitions.hex_81.hex_36.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_SmulSAddLeft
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
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound Formalism.MainNotions.N.Pv.LocalLengthBound.Ser
variable {LL : Type} [Field LL] {V : Type} [AddCommGroup V] [Module LL V]

theorem Formalism.MainNotions.N.Pv.LocalLengthBound.Ser.Dg_sub {Fil : ℤ → Submodule LL V} {s : ℤ} {f f' : ℤ → V} (h : Dg Fil s f)
    (h' : Dg Fil s f') : Dg Fil s (f - f') := by sorry
