-- Prove2me | Theorems.hex_df.hex_97.Thm_Formalism_MainNotions_flipOneThree_Pf_hwt_apply
-- name    : Formalism.MainNotions.flipOneThree.Pf.hwt_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:24:05.775216+00:00
-- url     : https://prove2.me/theorems/df970cde-ea00-5afa-a0b6-7984ac56c014
-- title:
--   Pf: hwt apply
-- statement:
--   The Pf construction uses the hwt apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/FinrankLetter.lean#L9-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/FinrankLetter.lean#L9-L23

import Definitions.hex_e3.hex_0e.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FinrankTensor
import Definitions.hex_17.hex_a6.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FinrankLetter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames

theorem Formalism.MainNotions.flipOneThree.Pf.hwt_apply (m A B : ℕ) (i : Fin (m + 2)) :
    hwt m A B i = if i = 0 then (A : ℤ) else if i = Fin.last (m + 1) then -(B : ℤ) else 0 := by sorry
