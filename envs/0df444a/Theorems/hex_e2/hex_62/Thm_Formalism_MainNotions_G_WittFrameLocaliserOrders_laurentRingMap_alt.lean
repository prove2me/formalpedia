-- Prove2me | Theorems.hex_e2.hex_62.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_laurentRingMap_alt
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.laurentRingMap_alt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:55:41.456319+00:00
-- url     : https://prove2.me/theorems/e26230b2-00d3-580b-8f66-b9f53de9b3b5
-- title:
--   Witt Frame Localiser Orders: laurent Ring Map alt
-- statement:
--   The Witt Frame Localiser Orders construction uses the laurent Ring Map alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L5651-L5653
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L5651-L5653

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
variable (R0 : Type) [CommRing R0] [IsDomain R0] (n : ℕ)
local notation "K0" => FractionRing R0

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.laurentRingMap_alt (k : ℤ) : laurentRingMap R0 n (LaurentPolynomial.T k) = LaurentPolynomial.T k := by sorry
