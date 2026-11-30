-- Prove2me | Theorems.hex_ea.hex_92.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bs_onTops_iff
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.bs_onTops_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:55:04.1136+00:00
-- url     : https://prove2.me/theorems/ea92fbd8-cc8b-5cd4-afa1-2b28a4e3ff40
-- title:
--   Witt Frame Localiser Orders: bs on Tops iff
-- statement:
--   The Witt Frame Localiser Orders construction uses the bs on Tops iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L1694-L1699
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L1694-L1699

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

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.bs_onTops_iff {R : Type*} [CommRing R] {n' r k : ℕ} (Fr : Frames n' r) (h : MvPolynomial (TV n' k) R) :
    OnTops Fr h ↔ h ∈ supported R {v : TV n' k | v.1 ∈ Fr.TT} := by sorry
