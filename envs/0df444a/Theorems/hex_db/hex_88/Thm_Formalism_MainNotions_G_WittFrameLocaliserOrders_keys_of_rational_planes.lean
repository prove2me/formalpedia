-- Prove2me | Theorems.hex_db.hex_88.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_keys_of_rational_planes
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.keys_of_rational_planes
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:55:39.470132+00:00
-- url     : https://prove2.me/theorems/db883c9b-7cec-503f-bd2c-beca93bae02a
-- title:
--   Witt Frame Localiser Orders: keys of rational planes
-- statement:
--   The Witt Frame Localiser Orders construction uses the keys of rational planes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L3577-L3577
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L3577-L3577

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

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.keys_of_rational_planes (D : Formalism.BasicNotions.D7) (h1 : RowsPairOnPlanes) : PointsLemma D := by sorry
