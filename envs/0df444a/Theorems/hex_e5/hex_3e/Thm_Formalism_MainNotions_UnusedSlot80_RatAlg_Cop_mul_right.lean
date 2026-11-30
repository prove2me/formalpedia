-- Prove2me | Theorems.hex_e5.hex_3e.Thm_Formalism_MainNotions_UnusedSlot80_RatAlg_Cop_mul_right
-- name    : Formalism.MainNotions.UnusedSlot80.RatAlg.Cop.mul_right
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:04:15.986386+00:00
-- url     : https://prove2.me/theorems/e53e6f10-fb93-5737-9888-b0c20cbbcb0f
-- title:
--   Cop: mul right
-- statement:
--   The Cop construction uses the mul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LocalInputsFromLiterature.lean#L16-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LocalInputsFromLiterature.lean#L16-L21

import Definitions.hex_45.hex_d1.Def_Formalism_SharpRestriction_LevelLetterCocycles_KillWinFromCut
import Definitions.hex_5a.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_PsCoprimeOf
import Definitions.hex_36.hex_1b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationUnramifiedOfRingCondition
import Definitions.hex_f5.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationPullbackOfRingCondition
import Definitions.hex_b4.hex_3c.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalInputsFromLiterature
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.RatAlg
variable {R : Type*} [CommRing R]

theorem Formalism.MainNotions.UnusedSlot80.RatAlg.Cop.mul_right {t a b c : R} (hb : Cop t a b) (hc : Cop t a c) : Cop t a (b * c) := by sorry
