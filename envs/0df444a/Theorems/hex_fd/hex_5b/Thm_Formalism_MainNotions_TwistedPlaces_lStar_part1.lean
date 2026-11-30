-- Prove2me | Theorems.hex_fd.hex_5b.Thm_Formalism_MainNotions_TwistedPlaces_lStar_part1
-- name    : Formalism.MainNotions.TwistedPlaces.lStar_part1
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T15:39:35.512134+00:00
-- url     : https://prove2.me/theorems/fd5bf3a1-713b-5552-aa88-7d7216b9767f
-- title:
--   Twisted Places: l Star part1
-- statement:
--   The Twisted Places construction uses the l Star part1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NEqRZeroMulXPow.lean#L254-L264
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NEqRZeroMulXPow.lean#L254-L264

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

theorem Formalism.MainNotions.TwistedPlaces.lStar_part1 : lStar L * ((D.R.n : ℝ) * (D.R.t : ℝ) ^ 2 * ((D.R.N D.R.m : ℝ) + D.R.t) * large₂ L ^ 2) ≤
    D.R.m * L.sc.b := by sorry
