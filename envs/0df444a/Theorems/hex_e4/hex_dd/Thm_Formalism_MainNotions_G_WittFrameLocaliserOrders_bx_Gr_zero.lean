-- Prove2me | Theorems.hex_e4.hex_dd.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bx_Gr_zero
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.bx_Gr_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:55:03.829735+00:00
-- url     : https://prove2.me/theorems/e4ddc9a6-fe1b-5462-b86e-43d1bf3d95df
-- title:
--   Witt Frame Localiser Orders: bx Gr zero
-- statement:
--   The Witt Frame Localiser Orders construction uses the bx Gr zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L3961-L3961
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L3961-L3961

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
variable {O : Type} [CommRing O] [IsDomain O] {n' k : ℕ}
variable {w : O} {r : ℕ}

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.bx_Gr_zero : bx_Gr w r (0 : MvPolynomial (TV n' k) (KK O)) := by sorry
