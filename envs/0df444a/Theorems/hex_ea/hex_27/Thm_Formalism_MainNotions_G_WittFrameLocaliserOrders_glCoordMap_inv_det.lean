-- Prove2me | Theorems.hex_ea.hex_27.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_glCoordMap_inv_det
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.glCoordMap_inv_det
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:55:16.909133+00:00
-- url     : https://prove2.me/theorems/ea279988-76e3-5b38-8b27-adce8e75ef59
-- title:
--   Witt Frame Localiser Orders: gl Coord Map inv det
-- statement:
--   The Witt Frame Localiser Orders construction uses the gl Coord Map inv det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L5614-L5629
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L5614-L5629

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
variable (R0 : Type) [CommRing R0] [IsDomain R0] (n : ℕ)
local notation "K0" => FractionRing R0

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.glCoordMap_inv_det : glCoordRingMap R0 n (IsLocalization.Away.invSelf (genMat R0 n).det) =
    IsLocalization.Away.invSelf (genMat K0 n).det := by sorry
