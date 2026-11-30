-- Prove2me | Theorems.hex_f9.hex_7c.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_witt_vector_constant_zero_dvd_p
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.witt_vector_constant_zero_dvd_p
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:57:12.530754+00:00
-- url     : https://prove2.me/theorems/f97cab79-7610-5db0-9105-31bb7a295e54
-- title:
--   Witt Frame Localiser Orders: witt vector constant zero dvd p
-- statement:
--   The Witt Frame Localiser Orders construction uses the witt vector constant zero dvd p property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L400-L411
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L400-L411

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

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.witt_vector_constant_zero_dvd_p {p f : ℕ} [Fact p.Prime] (x : WF p f) (hx : WittVector.constantCoeff x = 0) :
    ∃ y, x = (p : WF p f) * y := by sorry
