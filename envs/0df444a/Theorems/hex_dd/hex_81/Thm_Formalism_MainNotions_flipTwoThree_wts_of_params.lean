-- Prove2me | Theorems.hex_dd.hex_81.Thm_Formalism_MainNotions_flipTwoThree_wts_of_params
-- name    : Formalism.MainNotions.flipTwoThree.wts_of_params
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:06:54.16205+00:00
-- url     : https://prove2.me/theorems/dd813c30-971a-56c3-a520-004c09f42402
-- title:
--   flip Two Three: wts of params
-- statement:
--   The flip Two Three construction uses the wts of params property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/SevenLogLeLOfPowerBound.lean#L392-L398
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/SevenLogLeLOfPowerBound.lean#L392-L398

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_29.hex_b9.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_SevenLogLeLOfPowerBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions Formalism.MainNotions

theorem Formalism.MainNotions.flipTwoThree.wts_of_params {D : D7} {L : SizeData₂ D} (P : ParameterChoice' D L) (Cn : ℝ) (hCn : 3 ≤ Cn)
    (hx : 4 ≤ L.sc.x) (hX : L.sc.x ≤ L.sc.X') (u : D.what₂.Word) :
    Wts D u Cn L.sc.x L.sc.b L.sc.b' L.Sc L.etaSz := by sorry
