-- Prove2me | Theorems.hex_e1.hex_48.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bf_tp_shift
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.bf_tp_shift
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T12:34:22.184087+00:00
-- url     : https://prove2.me/theorems/e1485b16-3c36-5bde-94de-eeda7a712826
-- title:
--   Witt Frame Localiser Orders: bf tp shift
-- statement:
--   The Witt Frame Localiser Orders construction uses the bf tp shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L2399-L2403
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L2399-L2403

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
variable {n' : ℕ} [NeZero n'] (TT : Finset (Fin n')) (r u : ℕ)

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.bf_tp_shift {b : ℤ} (h : bf_MT TT r u b) (h' : bf_MT TT r u (b + n')) {c : ℕ} (h1 : 1 ≤ c)
    (h2 : c ≤ 6 * r + 1) (he : Even c) : bf_tp TT u (b + n') c = bf_tp TT u b c + n' := by sorry
