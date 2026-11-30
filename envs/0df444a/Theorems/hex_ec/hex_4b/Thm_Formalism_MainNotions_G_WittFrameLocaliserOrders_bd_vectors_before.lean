-- Prove2me | Theorems.hex_ec.hex_4b.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bd_vectors_before
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.bd_vectors_before
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T07:58:37.443951+00:00
-- url     : https://prove2.me/theorems/ec4be8c1-f89b-578e-b178-054dec463649
-- title:
--   Witt Frame Localiser Orders: bd vectors before
-- statement:
--   The Witt Frame Localiser Orders construction uses the bd vectors before property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L2194-L2222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L2194-L2222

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

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.bd_vectors_before {n' r : ℕ} [NeZero n'] (F : Frames n' r) (hr : 1 ≤ r)
    (hs : ∀ j : ℤ, ∀ i, i + 1 < r → F.fr j i < F.fr j (i + 1))
    (hn : ∀ j : ℤ, F.fr j (r - 1) < F.fr (j + 1) 0)
    (ht : ∀ j : ℤ, ∀ i, i < r → posOf n' (F.fr j i) ∈ F.TT ∧ Even (F.fr j i))
    (j x : ℤ) (hx : ¬ F.IsW j x) : r ≤ ((F.letters j).filter fun z => Even z ∧ z < x).card := by sorry
