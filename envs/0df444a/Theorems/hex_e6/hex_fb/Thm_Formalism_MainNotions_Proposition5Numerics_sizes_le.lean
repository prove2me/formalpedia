-- Prove2me | Theorems.hex_e6.hex_fb.Thm_Formalism_MainNotions_Proposition5Numerics_sizes_le
-- name    : Formalism.MainNotions.Proposition5Numerics.sizes_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-09T18:06:16.390272+00:00
-- url     : https://prove2.me/theorems/e6fb5ee0-24ee-5310-868c-2ce07065fdff
-- title:
--   Proposition5 Numerics: sizes le
-- statement:
--   The Proposition5 Numerics construction uses the sizes le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/SlackBoundReal.lean#L248-L333
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/SlackBoundReal.lean#L248-L333

import Definitions.hex_ab.hex_4a.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_TwiceValuationFactorialProduct
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_b6.hex_01.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_SlackBoundReal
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
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.G.WittFrameLocaliserOrders Formalism.MainNotions.G.symbolGeneratorData
variable {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {r J : ℕ} [NeZero J]

theorem Formalism.MainNotions.Proposition5Numerics.sizes_le (Dt : SignedChainData p O r J) (N k : ℕ) (a : ℝ) (hp : 2 ≤ p) (hr : 1 ≤ r) (hrk : r ≤ k)
    (hcard : Fintype.card (TL J Dt.nL r) ≤ N) (hnch : ∀ j, Dt.nch j = Dt.nL j + 1)
    (hd : ∀ x, (Dt.d x : ℝ) ≤ 2 * a) (ha2 : 2 ≤ a) (hpa : (p : ℝ) ≤ a) (h4N : 4 * (N : ℝ) ≤ a) (hra : (r : ℝ) ≤ a) :
    0 ≤ Dt.kp ∧ Dt.Dm + Dt.Dl + 3 * Dt.kp ≤ 20 * ((N : ℝ) * (k : ℝ) ^ 2 * Real.logb p a) := by sorry
