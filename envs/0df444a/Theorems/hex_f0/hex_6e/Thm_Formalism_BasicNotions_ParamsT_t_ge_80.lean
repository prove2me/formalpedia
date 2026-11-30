-- Prove2me | Theorems.hex_f0.hex_6e.Thm_Formalism_BasicNotions_ParamsT_t_ge_80
-- name    : Formalism.BasicNotions.ParamsT.t_ge_80
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:35:03.677696+00:00
-- url     : https://prove2.me/theorems/f06eadee-a483-5c9a-8fb2-030b7b31b13e
-- title:
--   Params T: t ge 80
-- statement:
--   The Params T construction uses the t ge 80 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/HeightBoundGeFourthPowerRank.lean#L37-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/HeightBoundGeFourthPowerRank.lean#L37-L48

import Definitions.hex_42.hex_d5.Def_Formalism_LocalRingCardinality_DataParamsT
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_85.hex_4c.Def_Formalism_LocalRingCardinality_HeightBoundGeFourthPowerRank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions

theorem Formalism.BasicNotions.ParamsT.t_ge_80 {D : D7} {L : SizeData₂ D} {P : ParameterChoice' D L} (T : ParamsT D L P) :
    80 * (D.R.r : ℝ) ^ ((7 : ℝ) / 2) ≤ (D.R.t : ℝ) := by sorry
