-- Prove2me | Theorems.hex_fe.hex_c2.Thm_P2M_FunctorialResolution_EmbeddedResolution_imageIdealSheaf_comap___eq_self_of_support_subset_a28a62e9f2f4
-- name    : P2M_FunctorialResolution_EmbeddedResolution_imageIdealSheaf_comap___eq_self_of_support_subset_a28a62e9f2f4
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T19:21:23.3259+00:00
-- url     : https://prove2.me/theorems/fec286ca-bb0b-5375-b7b4-e0352143f277
-- title:
--   P2 M Functorial Resolution Embedded Resolution image Ideal Sheaf comap   eq self of support subset a28a62e9f2f4: P2 M Functorial Resolution Embedded Resolution image Ideal Sheaf comap   eq self of sup
-- statement:
--   The P2 M Functorial Resolution Embedded Resolution image Ideal Sheaf comap   eq self of support subset a28a62e9f2f4 construction uses the P2 M Functorial Resolution Embedded Resolution image Ideal Sheaf comap   eq self of support subset a28a62e9f2f4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/IdealPrincipalization/DivisorReduction/ClopenStrictTransform.lean#L21-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/IdealPrincipalization/DivisorReduction/ClopenStrictTransform.lean#L21-L48

import Mathlib
import Definitions.hex_83.hex_52.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupCoproduct
import Definitions.hex_3f.hex_68.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupExistence
import Definitions.hex_f8.hex_36.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_Saturation
import Definitions.hex_f3.hex_6f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_BlowupSequenceRelations
import Definitions.hex_be.hex_8d.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_StrictTransform
import Definitions.hex_95.hex_22.Def_Development_ResolutionOfSingularities_Foundations_Blowup_StrictTransform
import Definitions.hex_13.hex_25.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_BlowupChartComputations
import Definitions.hex_28.hex_c7.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_StrictTransformSubscheme
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_cb.hex_22.Def_Development_ResolutionOfSingularities_EmbeddedResolution_AlgebraicPreliminaries_ClopenSubscheme
import Definitions.hex_05.hex_63.Def_Development_ResolutionOfSingularities_Foundations_Schemes_IdealSheafData
import Definitions.hex_16.hex_6c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReductionProperties
import Definitions.hex_7a.hex_03.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_AmbientCenterImage
import Definitions.hex_bb.hex_e2.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_ClopenStrictTransform
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
open FunctorialResolution FunctorialResolution.EmbeddedResolution

theorem P2M_FunctorialResolution_EmbeddedResolution_imageIdealSheaf_comap___eq_self_of_support_subset_a28a62e9f2f4 {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (U : Y.Opens) (_hU : IsClosed (U : Set Y))
    (hZ : (Z.support : Set Y) ⊆ (U : Set Y)) :
    imageIdealSheaf U.ι (Z.comap U.ι) = Z := by sorry

alias «FunctorialResolution».«EmbeddedResolution».«imageIdealSheaf_comap_ι_eq_self_of_support_subset» := P2M_FunctorialResolution_EmbeddedResolution_imageIdealSheaf_comap___eq_self_of_support_subset_a28a62e9f2f4
