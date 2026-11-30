-- Prove2me | Theorems.hex_f6.hex_d9.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bd_letters_card
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.bd_letters_card
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T12:34:26.800052+00:00
-- url     : https://prove2.me/theorems/f6d90248-3e9e-5137-8c8f-047cb0329d5d
-- title:
--   Witt Frame Localiser Orders: bd letters card
-- statement:
--   The Witt Frame Localiser Orders construction uses the bd letters card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L2129-L2141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L2129-L2141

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

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.bd_letters_card {n' r : ℕ} [NeZero n'] (F : Frames n' r) (L₂ K r' : ℕ) (de h x : ℝ)
    (hGn : goodG' r' de h x ≤ n') (hg : IsGoodOrbit n' F.TT L₂ K r' de h x) (j : ℤ)
    (hlen : F.fr j (r - 1) - F.fr (j - 1) 0 < goodG' r' de h x) : (F.letters j).card ≤ orbitWindowCount r' de h x := by sorry
