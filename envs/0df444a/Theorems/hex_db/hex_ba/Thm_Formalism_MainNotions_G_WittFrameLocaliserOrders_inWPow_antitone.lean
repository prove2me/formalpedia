-- Prove2me | Theorems.hex_db.hex_ba.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_inWPow_antitone
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.inWPow_antitone
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:00:52.837396+00:00
-- url     : https://prove2.me/theorems/dbbad8a4-5614-43fd-89af-8c87bb4b50af
-- title:
--   Witt Frame Localiser Orders: in WPow antitone
-- statement:
--   The Witt Frame Localiser Orders construction uses the in WPow antitone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L1159-L1162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L1159-L1162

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
variable {O : Type} [CommRing O] [IsDomain O] {σ : Type}

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.inWPow_antitone {w : O} {P : MvPolynomial σ (KK O)} {i j : ℕ} (h : i ≤ j) (hP : InWj w P j) :
    InWj w P i := by sorry
