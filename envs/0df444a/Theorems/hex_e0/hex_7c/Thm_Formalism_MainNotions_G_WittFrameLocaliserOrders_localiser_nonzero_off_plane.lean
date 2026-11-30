-- Prove2me | Theorems.hex_e0.hex_7c.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_localiser_nonzero_off_plane
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.localiser_nonzero_off_plane
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:05:03.037018+00:00
-- url     : https://prove2.me/theorems/e07c1c37-dcfd-4da5-8ad4-0bada6c23981
-- title:
--   Witt Frame Localiser Orders: localiser nonzero off plane
-- statement:
--   The Witt Frame Localiser Orders construction uses the localiser nonzero off plane property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L714-L740
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L714-L740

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
variable {p f r k : ℕ} [Fact p.Prime]

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.localiser_nonzero_off_plane : LocaliserNonzeroOffPlane := by sorry
