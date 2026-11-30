-- Prove2me | Theorems.hex_fd.hex_7a.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bx_Gr_sig
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.bx_Gr_sig
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:59:52.884159+00:00
-- url     : https://prove2.me/theorems/fd7a4838-c0eb-4bff-9daf-5996db1550dc
-- title:
--   Witt Frame Localiser Orders: bx Gr sig
-- statement:
--   The Witt Frame Localiser Orders construction uses the bx Gr sig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L4008-L4010
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L4008-L4010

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
variable {p n' : ℕ} [Fact p.Prime] [NeZero n'] {O : Type} [CommRing O] [IsDomain O] [Algebra (WF p n') O] {k : ℕ}

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.bx_Gr_sig (w : O) (r : ℕ) (g : Matrix (Fin k) (Fin k) (WF p n')) (s : ℤ) (a b : Fin k) :
    bx_Gr w r (C (sigMat p n' O g s a b) : MvPolynomial (TV n' k) (KK O)) := by sorry
