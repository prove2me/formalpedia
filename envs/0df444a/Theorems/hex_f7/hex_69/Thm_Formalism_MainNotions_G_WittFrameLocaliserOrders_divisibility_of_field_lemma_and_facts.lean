-- Prove2me | Theorems.hex_f7.hex_69.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_divisibility_of_field_lemma_and_facts
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.divisibility_of_field_lemma_and_facts
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:55:25.320645+00:00
-- url     : https://prove2.me/theorems/f769fcd5-377f-5ffc-9e49-e30628e09fc0
-- title:
--   Witt Frame Localiser Orders: divisibility of field lemma and facts
-- statement:
--   The Witt Frame Localiser Orders construction uses the divisibility of field lemma and facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L4861-L4902
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L4861-L4902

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

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.divisibility_of_field_lemma_and_facts (D : Formalism.BasicNotions.D7) (hE : FieldMultidegreeDivisibility) (hB : IntegralToFieldBaseChange) (hC : ComponentsPreserveValuation)
    (hG : GaussQuotientIntegral) : Conclusion5 D := by sorry
