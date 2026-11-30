-- Prove2me | Theorems.hex_ec.hex_72.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_real_bound_of_term_symbols
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.real_bound_of_term_symbols
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:01:34.566835+00:00
-- url     : https://prove2.me/theorems/ec72ef42-eaae-42a4-8490-7ce3d12481e1
-- title:
--   Witt Frame Localiser Orders: real bound of term symbols
-- statement:
--   The Witt Frame Localiser Orders construction uses the real bound of term symbols property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L5769-L5790
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L5769-L5790

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.real_bound_of_term_symbols (D : Formalism.BasicNotions.D7) (CLa CD Csz : ℝ) (h4 : Conclusion4 D) (h : SymbolRealisabilityRemaining D CLa CD Csz) :
    Conclusion6 D CLa CD Csz := by sorry
