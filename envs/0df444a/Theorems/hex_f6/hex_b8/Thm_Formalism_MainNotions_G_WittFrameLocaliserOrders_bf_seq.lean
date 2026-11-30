-- Prove2me | Theorems.hex_f6.hex_b8.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bf_seq
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.bf_seq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T08:51:03.648241+00:00
-- url     : https://prove2.me/theorems/f6b84560-aeab-406e-bef0-f9144f0adb54
-- title:
--   Witt Frame Localiser Orders: bf seq
-- statement:
--   The Witt Frame Localiser Orders construction uses the bf seq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L2866-L2969
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L2866-L2969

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
open Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
variable {n' : ℕ} [NeZero n']

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.bf_seq (TT : Finset (Fin n')) (r u M : ℕ) (hn : Even n') (hu : 1 ≤ u)
    (hcond : Formalism.G0.CondTiles n' (TT.map Fin.valEmbedding) r u M) (hMt : M + 1 < n' / ((6 * r + 1) * u)) :
    ∃ (J : ℕ) (B : ℤ → ℤ) (sidx : ℤ → ℕ), bf_Seq TT r u M J B sidx := by sorry
