-- Prove2me | Theorems.hex_e8.hex_74.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_frame_last_lt_next_first
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.frame_last_lt_next_first
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:55:08.202844+00:00
-- url     : https://prove2.me/theorems/e87459f8-9cbb-5b29-9974-40b66683b4fc
-- title:
--   Witt Frame Localiser Orders: frame last lt next first
-- statement:
--   The Witt Frame Localiser Orders construction uses the frame last lt next first property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L5491-L5501
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L5491-L5501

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

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.frame_last_lt_next_first {n' r : ℕ} [NeZero n'] (Fr : Frames n' r) (L₁ N₁ : ℕ) (hV : Fr.Valid L₁ N₁) (hr : 1 ≤ r)
    (j : ℤ) : ∀ t : ℕ, Fr.fr j (r - 1) < Fr.fr (j + 1 + t) 0 := by sorry
