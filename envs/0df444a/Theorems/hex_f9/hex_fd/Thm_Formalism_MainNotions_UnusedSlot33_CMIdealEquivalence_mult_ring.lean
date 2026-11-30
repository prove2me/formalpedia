-- Prove2me | Theorems.hex_f9.hex_fd.Thm_Formalism_MainNotions_UnusedSlot33_CMIdealEquivalence_mult_ring
-- name    : Formalism.MainNotions.UnusedSlot33.CMIdealEquivalence.mult_ring
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:50:58.09713+00:00
-- url     : https://prove2.me/theorems/f9fd1013-b53a-5ea5-aa19-ad95bfe8823e
-- title:
--   CMIdeal Equivalence: mult ring
-- statement:
--   The CMIdeal Equivalence construction uses the mult ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/LemmaOneEightOfPolarisation.lean#L24-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/LemmaOneEightOfPolarisation.lean#L24-L38

import Mathlib
import Definitions.hex_b8.hex_0e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_SecondPropositionEveryLocalisation
import Definitions.hex_39.hex_29.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_LemmaOneEightOfPolarisation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot33
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory Formalism.TwoAdicCyclotomicDecomposition Ideal IntermediateField
open scoped Pointwise
open Formalism.MainNotions.UnusedSlot33.SlopeTestRemainingChoices
open Formalism.MainNotions.UnusedSlot33.CMIdealEquivalence

theorem Formalism.MainNotions.UnusedSlot33.CMIdealEquivalence.mult_ring {M : Type} [Field M] [NumberField M]
    (I : FractionalIdeal (nonZeroDivisors (𝓞 M)) M) (hI : I ≠ 0) (x : M) :
    (∀ y ∈ I, x * y ∈ I) ↔ IsIntegral ℤ x := by sorry
