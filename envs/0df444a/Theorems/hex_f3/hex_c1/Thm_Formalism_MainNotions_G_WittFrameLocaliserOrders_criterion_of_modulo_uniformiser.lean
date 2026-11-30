-- Prove2me | Theorems.hex_f3.hex_c1.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_criterion_of_modulo_uniformiser
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.criterion_of_modulo_uniformiser
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:56:28.104516+00:00
-- url     : https://prove2.me/theorems/f3c16e70-35fd-5f88-b2a5-f6907c3dd776
-- title:
--   Witt Frame Localiser Orders: criterion of modulo uniformiser
-- statement:
--   The Witt Frame Localiser Orders construction uses the criterion of modulo uniformiser property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L5818-L5818
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L5818-L5818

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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.criterion_of_modulo_uniformiser (D : Formalism.BasicNotions.D7) (h : bd_RestCritModW D) : SpaceCriterionModuloUniformiser D := by sorry
