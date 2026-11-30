-- Prove2me | Theorems.hex_dd.hex_c4.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_graded_order_mul_mem
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.graded_order_mul_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:55:20.477363+00:00
-- url     : https://prove2.me/theorems/ddc4bef3-93fe-5162-bd4b-6a0f4ec48059
-- title:
--   Witt Frame Localiser Orders: graded order mul mem
-- statement:
--   The Witt Frame Localiser Orders construction uses the graded order mul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L847-L868
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L847-L868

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
variable {O : Type} [CommRing O] [IsDomain O] {n' r k : ℕ} (w : O) (Fr : Frames n' r)

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.graded_order_mul_mem {E1 E2 : ℕ} {T1 T2 : MvPolynomial (TV n' k) (KK O)} (h1 : T1 ∈ uniformiserMonomialTerms w Fr E1)
    (h2 : T2 ∈ uniformiserMonomialTerms w Fr E2) : T1 * T2 ∈ uniformiserMonomialTerms w Fr (E1 + E2) := by sorry
