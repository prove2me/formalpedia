-- Prove2me | Theorems.hex_f3.hex_82.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bs_top_DtopProd
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.bs_top_DtopProd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:01:30.970424+00:00
-- url     : https://prove2.me/theorems/f382c040-78d9-4407-93d9-d5946cec5710
-- title:
--   Witt Frame Localiser Orders: bs top Dtop Prod
-- statement:
--   The Witt Frame Localiser Orders construction uses the bs top Dtop Prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L1763-L1765
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L1763-L1765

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
variable {r : ℕ} (Fr : Frames n' r)

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.bs_top_DtopProd (hrk : r ≤ k) (g : Matrix (Fin k) (Fin k) (WF p n')) (mu : ℕ) :
    DtopProd p n' O Fr hrk g mu ∈ supported (KK O) {v : TV n' k | v.1 ∈ Fr.TT} := by sorry
