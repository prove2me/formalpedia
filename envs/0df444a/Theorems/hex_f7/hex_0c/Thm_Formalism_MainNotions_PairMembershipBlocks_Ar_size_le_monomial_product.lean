-- Prove2me | Theorems.hex_f7.hex_0c.Thm_Formalism_MainNotions_PairMembershipBlocks_Ar_size_le_monomial_product
-- name    : Formalism.MainNotions.PairMembershipBlocks.Ar.size_le_monomial_product
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T07:54:40.300726+00:00
-- url     : https://prove2.me/theorems/f70cc913-a853-5580-a6cf-813171955529
-- title:
--   Ar: size le monomial product
-- statement:
--   The Ar construction uses the size le monomial product property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/FortyEightBoundArith.lean#L26-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/FortyEightBoundArith.lean#L26-L37

import Definitions.hex_10.hex_22.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_OldestFar
import Definitions.hex_cb.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_FortyEightBoundArith
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C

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
open Formalism Formalism.MainNotions Formalism.MainNotions.PairMembershipBlocks
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G.WittFrameLocaliserOrders Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.PairMembershipBlocks.Ar

theorem Formalism.MainNotions.PairMembershipBlocks.Ar.size_le_monomial_product (C k r N Q cS e Y : ℝ) (hC : 1 ≤ C) (hk : 1 ≤ k) (hr : 1 ≤ r) (hN : 1 ≤ N) (hQ : 1 ≤ Q)
    (hcS : 1 ≤ cS) (he : 0 ≤ e) (hY : 0 ≤ Y) : Y * k ^ 2 * Q ≤ C * k ^ 3 * r ^ 2 * N * Q ^ 5 * (cS + e) * Y := by sorry
