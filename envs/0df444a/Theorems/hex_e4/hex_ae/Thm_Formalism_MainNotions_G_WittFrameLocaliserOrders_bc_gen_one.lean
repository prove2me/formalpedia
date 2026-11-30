-- Prove2me | Theorems.hex_e4.hex_ae.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bc_gen_one
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.bc_gen_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:55:20.736926+00:00
-- url     : https://prove2.me/theorems/e4ae818c-9e5b-5ce3-bd78-8156d70561b7
-- title:
--   Witt Frame Localiser Orders: bc gen one
-- statement:
--   The Witt Frame Localiser Orders construction uses the bc gen one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L4232-L4235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L4232-L4235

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
variable {p n' r k : ℕ} [Fact p.Prime] [NeZero n'] {O : Type} [CommRing O] [IsDomain O] [Algebra (WF p n') O]
  (w : O) (Fr : Frames n' r) (Q : ℕ) (g : Matrix (Fin k) (Fin k) (WF p n'))
variable {w Fr Q g}
variable (Fr)
variable {Fr}
variable (w Fr Q g)

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.bc_gen_one (Dl : ℕ → MvPolynomial (TV n' k) (KK O)) :
    (1 : MvPolynomial (TV n' k) (KK O)) ∈ bc_gen w Fr Q g Dl 0 0 := by sorry
