-- Prove2me | Theorems.hex_f4.hex_23.Thm_Formalism_MainNotions_TwistedPlaces_lStar_le_b
-- name    : Formalism.MainNotions.TwistedPlaces.lStar_le_b
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T15:39:04.585532+00:00
-- url     : https://prove2.me/theorems/f4232f5a-a0dc-53fd-a281-4cbaeaa031c1
-- title:
--   Twisted Places: l Star le b
-- statement:
--   The Twisted Places construction uses the l Star le b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NEqRZeroMulXPow.lean#L296-L300
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NEqRZeroMulXPow.lean#L296-L300

import Definitions.hex_48.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_MemPrimesOverOfMem
import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TwistedPlaces
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
variable {D : D7} (L : SizeData₂ D)

theorem Formalism.MainNotions.TwistedPlaces.lStar_le_b : lStar L ≤ L.sc.b := by sorry
