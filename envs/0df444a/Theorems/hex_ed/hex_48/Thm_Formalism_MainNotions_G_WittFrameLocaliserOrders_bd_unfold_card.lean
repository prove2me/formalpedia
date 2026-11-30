-- Prove2me | Theorems.hex_ed.hex_48.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bd_unfold_card
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.bd_unfold_card
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T07:47:55.533059+00:00
-- url     : https://prove2.me/theorems/ed482e1f-e083-4968-b1dc-322cc097dfc0
-- title:
--   Witt Frame Localiser Orders: bd unfold card
-- statement:
--   The Witt Frame Localiser Orders construction uses the bd unfold card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L1857-L1912
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L1857-L1912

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

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.bd_unfold_card {n' : ℕ} [NeZero n'] (TT : Finset (Fin n')) (y : ℤ) (L : ℕ) (hL : L ≤ n') :
    ((Finset.Ico y (y + L)).filter fun t => posOf n' t ∈ TT).card ≤
      (TT.map Fin.valEmbedding ∩ Formalism.G0.window n' (y % (n' : ℤ)).toNat L).card := by sorry
