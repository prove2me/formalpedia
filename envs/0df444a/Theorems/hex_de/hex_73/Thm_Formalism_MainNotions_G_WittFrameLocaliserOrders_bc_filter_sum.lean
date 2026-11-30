-- Prove2me | Theorems.hex_de.hex_73.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bc_filter_sum
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.bc_filter_sum
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:55:20.468602+00:00
-- url     : https://prove2.me/theorems/de735cff-a2a3-5057-9709-3c57c763332e
-- title:
--   Witt Frame Localiser Orders: bc filter sum
-- statement:
--   The Witt Frame Localiser Orders construction uses the bc filter sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L4681-L4684
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L4681-L4684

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
open MvPolynomial Finset Classical Pointwise
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.bc_filter_sum {n' k : ℕ} (r : ℕ) (m : TV n' k →₀ ℕ) :
    (m.filter (IsNormal r)).sum (fun _ a => a) = normDeg r m := by sorry
