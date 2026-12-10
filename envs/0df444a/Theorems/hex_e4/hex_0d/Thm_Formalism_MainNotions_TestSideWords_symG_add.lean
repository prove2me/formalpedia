-- Prove2me | Theorems.hex_e4.hex_0d.Thm_Formalism_MainNotions_TestSideWords_symG_add
-- name    : Formalism.MainNotions.TestSideWords.symG_add
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T19:06:18.753669+00:00
-- url     : https://prove2.me/theorems/e40deef8-41ac-5413-a2bc-5cd5ef958fa9
-- title:
--   Test Side Words: sym G add
-- statement:
--   The Test Side Words construction uses the sym G add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TwistedSubstitution/Lemma5aGeneratorProducts.lean#L57-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TwistedSubstitution/Lemma5aGeneratorProducts.lean#L57-L62

import Definitions.hex_61.hex_b0.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_Lemma5aMonomial
import Definitions.hex_80.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_Lemma5aGeneratorProducts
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
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting
variable (p : ℕ) {n' m r K : ℕ} [NeZero n'] [NeZero r] [NeZero K] (O : Type) [CommRing O] [IsDomain O]
  (hk : m + 1 = r + K) (F : Frames n' r)

theorem Formalism.MainNotions.TestSideWords.symG_add (l : Fin n' × Fin (r + K) →₀ ℕ) (ga : TV n' (m + 1) →₀ ℕ) (x : ℤ → SegRing O r K) (k : ℕ)
    (hk' : k ∈ Finset.range F.J) (a b : SegRing O r K) :
    symG p O hk F l ga (Function.update x (k : ℤ) (a + b)) =
      symG p O hk F l ga (Function.update x (k : ℤ) a) + symG p O hk F l ga (Function.update x (k : ℤ) b) := by sorry
