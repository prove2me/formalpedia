-- Prove2me | Theorems.hex_de.hex_04.Thm_Formalism_MainNotions_flipTwoThree_stdSlopeLow_holds
-- name    : Formalism.MainNotions.flipTwoThree.stdSlopeLow_holds
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T07:39:19.589744+00:00
-- url     : https://prove2.me/theorems/de0492d8-b3bd-4e86-8f5e-42ccdff87e8e
-- title:
--   flip Two Three: std Slope Low holds
-- statement:
--   The flip Two Three construction uses the std Slope Low holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/UnitTraceSumBounds/UpperSlopeOfMaximalConstant.lean#L7-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/UnitTraceSumBounds/UpperSlopeOfMaximalConstant.lean#L7-L7

import Definitions.hex_f2.hex_29.Def_Formalism_SharpRestriction_GlobalSchurBounds_SlopeMaxOpenOfHookTwoLeV
import Definitions.hex_69.hex_54.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_StdSlopeLow
import Definitions.hex_f7.hex_f9.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HookBound
import Definitions.hex_d6.hex_1d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_UpperSlopeOfMaximalConstant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree

theorem Formalism.MainNotions.flipTwoThree.stdSlopeLow_holds : StdSlopeLow := by sorry
