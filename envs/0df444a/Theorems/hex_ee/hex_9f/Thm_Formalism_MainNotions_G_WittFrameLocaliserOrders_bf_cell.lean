-- Prove2me | Theorems.hex_ee.hex_9f.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bf_cell
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.bf_cell
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:34:25.691432+00:00
-- url     : https://prove2.me/theorems/ee9f2299-357f-5035-b677-618a6c53f83f
-- title:
--   Witt Frame Localiser Orders: bf cell
-- statement:
--   The Witt Frame Localiser Orders construction uses the bf cell property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L2532-L2565
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L2532-L2565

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
variable {TT r u} {J : ℕ} {B : ℤ → ℤ} (hr : 2 ≤ r) (hu : 1 ≤ u) (hMT : ∀ j, bf_MT TT r u (B j))
  (hstep : ∀ j, B j + ((6 * r + 1 : ℕ) : ℤ) * u ≤ B (j + 1))

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.bf_cell {b : ℤ} (h : bf_MT TT r u b) (s : ℕ) (q : ℤ)
    (hb : b = (n' : ℤ) * q + (s : ℤ) * (((6 * r + 1 : ℕ) : ℤ) * u)) (hs : s < n' / ((6 * r + 1) * u)) {c : ℕ}
    (h1 : 1 ≤ c) (h2 : c ≤ 6 * r + 1) (he : Even c) :
    (bf_tp TT u b c % (n' : ℤ)).toNat ∈ Formalism.G0.cell r u s c := by sorry
