-- Prove2me | Theorems.hex_fb.hex_6e.Thm_Formalism_MainNotions_flipTwoThree_sub_aux
-- name    : Formalism.MainNotions.flipTwoThree.sub_aux
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T13:07:48.385279+00:00
-- url     : https://prove2.me/theorems/fb6eed9b-405d-54f4-ba99-50f595c9bf60
-- title:
--   flip Two Three: sub aux
-- statement:
--   The flip Two Three construction uses the sub aux property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/SevenLogLeLOfPowerBound.lean#L254-L268
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/SevenLogLeLOfPowerBound.lean#L254-L268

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

theorem Formalism.MainNotions.flipTwoThree.sub_aux (R : Ranks) (j : ℕ) :
    0 ≤ (R.k : ℝ) / 2 + (2 * ((j : ℝ) + 1) - 1) * ((R.t : ℝ) + 1) / 2 ∧
    (j < R.m → (R.k : ℝ) / 2 + (2 * ((j : ℝ) + 1) - 1) * ((R.t : ℝ) + 1) / 2 ≤ R.N R.m) := by sorry
