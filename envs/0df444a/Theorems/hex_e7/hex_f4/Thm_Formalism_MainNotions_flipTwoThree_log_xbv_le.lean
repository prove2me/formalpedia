-- Prove2me | Theorems.hex_e7.hex_f4.Thm_Formalism_MainNotions_flipTwoThree_log_xbv_le
-- name    : Formalism.MainNotions.flipTwoThree.log_xbv_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:20:07.868138+00:00
-- url     : https://prove2.me/theorems/e7f4c36d-4fae-4948-9b03-2ebf6c783f4d
-- title:
--   flip Two Three: log xbv le
-- statement:
--   The flip Two Three construction uses the log xbv le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/SevenLogLeLOfPowerBound.lean#L472-L500
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/SevenLogLeLOfPowerBound.lean#L472-L500

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_29.hex_b9.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_SevenLogLeLOfPowerBound
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE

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

theorem Formalism.MainNotions.flipTwoThree.log_xbv_le {D : D7} (L : SizeData₂ D)
    (hlx : 7 * Real.log L.sc.x ≤ L.sc.L)
    (hln : Real.log D.R.n ≤ 3 * Real.log L.sc.x)
    (hq : Real.log D.host.q ≤ L.sc.L) (hd : Real.log D.host.d ≤ L.sc.L)
    (hrd : D.host.rdE ≤ 2 * (D.R.n : ℝ) ^ 2 * Real.sqrt ((D.host.q : ℝ) * D.host.d)) :
    Real.log (L.sc.x * L.sc.b * D.host.v) ≤ 3 * L.sc.L := by sorry
