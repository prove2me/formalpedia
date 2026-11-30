-- Prove2me | Theorems.hex_e7.hex_f1.Thm_Formalism_BasicNotions_ParamsT_nV_ge
-- name    : Formalism.BasicNotions.ParamsT.nV_ge
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T03:30:14.16705+00:00
-- url     : https://prove2.me/theorems/e7f1c446-689e-4969-818e-9ddecf0488ee
-- title:
--   Params T: n V ge
-- statement:
--   The Params T construction uses the n V ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/NFLeTwoMulTSq.lean#L33-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/NFLeTwoMulTSq.lean#L33-L35

import Definitions.hex_85.hex_4c.Def_Formalism_LocalRingCardinality_HeightBoundGeFourthPowerRank
import Definitions.hex_af.hex_6d.Def_Formalism_LocalRingCardinality_NFLeTwoMulTSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions

theorem Formalism.BasicNotions.ParamsT.nV_ge {D : D7} {L : SizeData₂ D} {P : ParameterChoice' D L} (T : ParamsT D L P) :
    8 * D.R.f * D.R.r + 4 ≤ D.R.nV := by sorry
