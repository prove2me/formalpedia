-- Prove2me | Theorems.hex_db.hex_e6.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_level_degree_nonneg
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.level_degree_nonneg
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T07:32:01.563557+00:00
-- url     : https://prove2.me/theorems/dbe6f338-5609-4ece-8f51-2a33147aa03d
-- title:
--   Witt Frame Localiser Orders: level degree nonneg
-- statement:
--   The Witt Frame Localiser Orders construction uses the level degree nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L5152-L5155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L5152-L5155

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

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.level_degree_nonneg {n' r : ℕ} [NeZero n'] (p : ℕ) (Fr : Frames n' r) (deg : Fin n' → ℕ) (j x : ℤ) :
    0 ≤ Bo p Fr deg j x := by sorry
