-- Prove2me | Theorems.hex_f7.hex_3f.Thm_Formalism_MainNotions_NormalSetCounting_lam_prod_le
-- name    : Formalism.MainNotions.NormalSetCounting.lam_prod_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:15:10.090961+00:00
-- url     : https://prove2.me/theorems/f73fbd4c-d083-58c9-93dc-0e4b22455ed6
-- title:
--   Normal Set Counting: lam prod le
-- statement:
--   The Normal Set Counting construction uses the lam prod le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PolynomialLevels/LowestWeightNonposOffSet.lean#L347-L377
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PolynomialLevels/LowestWeightNonposOffSet.lean#L347-L377

import Definitions.hex_6b.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_PolynomialLevels_TlNonempty
import Definitions.hex_35.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PreChainLe
import Definitions.hex_70.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembDd
import Definitions.hex_48.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MemSupportSumMonomial
import Definitions.hex_55.hex_9d.Def_Formalism_SharpRestriction_GrowthBounds_PolynomialLevels_LowestWeightNonposOffSet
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
open Formalism Formalism.MainNotions Formalism.MainNotions.NormalSetCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.Proposition5Numerics Formalism.MainNotions.PairMembershipBlocks
variable {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {n' r : ℕ} [NeZero n'] [NeZero r]
  {Fr : Frames n' r} {L₁ N₁ : ℕ} {J : ℕ} [NeZero J] (Dt : SignedChainData p O r J) {K : ℕ} [NeZero K]

theorem Formalism.MainNotions.NormalSetCounting.lam_prod_le (hV : Fr.Valid L₁ N₁) (hJ : J = Fr.J) (hnL : ∀ j, Dt.nL j = (Fr.LLset (segZ j)).card)
    (hsgn : ∀ j l, Dt.sgn j l = decide (Even (llPos Fr (segZ j) l.val)))
    (G : ℤ → MvPolynomial (ℤ × Fin K) O)
    (hG : ∀ i : ℕ, i < Fr.J → G i ∈ supported O {v : ℤ × Fin K | v.1 ∈ Fr.letters i ∧ ¬ Fr.IsW i v.1})
    (j : ZMod J) (S : Set (TL J Dt.nL r)) (Sz : Set ℤ) (hSj : ∀ t ∈ S, t.1 = j)
    (hS : ∀ s, (⟨j, s⟩ : TL J Dt.nL r) ∈ S ↔ posTL Fr (⟨j, s⟩ : TL J Dt.nL r) ∈ Sz) :
    lam1S Dt.trueLet S (∏ i ∈ Finset.range Fr.J, Rn Fr Dt.nL (G i)) ≤ lam1S LZ Sz (G (segZ j)) := by sorry
