-- Prove2me | Theorems.hex_ec.hex_88.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_inWj_of_isKeyProduct
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.inWj_of_isKeyProduct
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:55:39.596132+00:00
-- url     : https://prove2.me/theorems/ec8881d2-780c-5da0-851c-49c6f742eea7
-- title:
--   Witt Frame Localiser Orders: in Wj of is Key Product
-- statement:
--   The Witt Frame Localiser Orders construction uses the in Wj of is Key Product property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L4150-L4156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L4150-L4156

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

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.inWj_of_isKeyProduct {A : MvPolynomial (TV n' k) (KK O)} {s : ℕ} (hA : bc_KP w Fr Q g A s) : InWj w A s := by sorry
