-- Prove2me | Theorems.hex_ea.hex_2c.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_mul_add_le_of_succ_le
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.mul_add_le_of_succ_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:55:44.533339+00:00
-- url     : https://prove2.me/theorems/ea2c18ae-8e39-5f4f-a7fa-4e95fdc9ebee
-- title:
--   Witt Frame Localiser Orders: mul add le of succ le
-- statement:
--   The Witt Frame Localiser Orders construction uses the mul add le of succ le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L2317-L2320
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L2317-L2320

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
open Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
variable {n' : ℕ} [NeZero n'] (TT : Finset (Fin n')) (r u : ℕ)

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.mul_add_le_of_succ_le {c c' : ℕ} (h : c + 1 ≤ c') (u : ℕ) : (c : ℤ) * u + u ≤ (c' : ℤ) * u := by sorry
