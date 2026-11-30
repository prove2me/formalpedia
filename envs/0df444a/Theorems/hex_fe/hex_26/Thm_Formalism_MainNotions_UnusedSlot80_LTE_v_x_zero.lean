-- Prove2me | Theorems.hex_fe.hex_26.Thm_Formalism_MainNotions_UnusedSlot80_LTE_v_x_zero
-- name    : Formalism.MainNotions.UnusedSlot80.LTE.v_x_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:09:55.989562+00:00
-- url     : https://prove2.me/theorems/fe26023c-da90-4ad3-96a9-31910e4539de
-- title:
--   LTE: v x zero
-- statement:
--   The LTE construction uses the v x zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NatCastEqZeroOfNotDvd.lean#L67-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NatCastEqZeroOfNotDvd.lean#L67-L69

import Mathlib
import Definitions.hex_9a.hex_cb.Def_Formalism_SharpRestriction_LevelLetterCocycles_NatCastEqZeroOfNotDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.LTE
variable {K : Type*} [Field K] (v : AddValuation K (WithTop ℚ))

theorem Formalism.MainNotions.UnusedSlot80.LTE.v_x_zero {x : K} (hy : 0 < v (x - 1)) : v x = 0 := by sorry
