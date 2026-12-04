-- Prove2me | Theorems.hex_f5.hex_0d.Thm_Formalism_MainNotions_TestSideCounting_lemma4_element_normal_degree
-- name    : Formalism.MainNotions.TestSideCounting.lemma4_element_normal_degree
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T15:05:42.730411+00:00
-- url     : https://prove2.me/theorems/f50d04d4-d79e-5e72-8f3d-a0e9aea20aba
-- title:
--   Test Side Counting: lemma4 element normal degree
-- statement:
--   The Test Side Counting construction uses the lemma4 element normal degree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/Lemma4ElementZero.lean#L11-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/Lemma4ElementZero.lean#L11-L24

import Definitions.hex_84.hex_54.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_OneSidedLemma4Realisable
import Definitions.hex_79.hex_9c.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_Lemma4ElementZero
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
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14

theorem Formalism.MainNotions.TestSideCounting.lemma4_element_normal_degree {p n' r : ℕ} [NeZero n'] {K : ℕ} [NeZero r] [NeZero K] {O : Type} [CommRing O] [IsDomain O]
    {Fr : Frames n' r} {N₁ G' cP : ℕ} {deg : Fin n' → ℕ} {Y : ℝ} {k : ℕ} (hk : k = r + K) {o : ℕ}
    {sig : MvPolynomial (TV n' k) (KK O)} (hs : OneSidedLemma4Element p K O Fr N₁ G' cP deg Y hk o sig) :
    ∀ mm ∈ sig.support, normDeg r mm = o := by sorry
