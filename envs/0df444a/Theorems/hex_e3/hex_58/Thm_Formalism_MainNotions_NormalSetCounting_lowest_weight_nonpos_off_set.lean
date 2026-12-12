-- Prove2me | Theorems.hex_e3.hex_58.Thm_Formalism_MainNotions_NormalSetCounting_lowest_weight_nonpos_off_set
-- name    : Formalism.MainNotions.NormalSetCounting.lowest_weight_nonpos_off_set
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:07:54.655537+00:00
-- url     : https://prove2.me/theorems/e358b42f-5782-55c7-8009-7ee17ce3c245
-- title:
--   Normal Set Counting: lowest weight nonpos off set
-- statement:
--   The Normal Set Counting construction uses the lowest weight nonpos off set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PolynomialLevels/LowestWeightNonposOffSet.lean#L35-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PolynomialLevels/LowestWeightNonposOffSet.lean#L35-L40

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
variable {R : Type} [CommRing R] {ι : Type} {n : ℕ}

theorem Formalism.MainNotions.NormalSetCounting.lowest_weight_nonpos_off_set [NeZero n] (LL : Letters ι) (S : Set ι) (F : MvPolynomial (ι × Fin n) R)
    (h : ∀ v ∈ F.vars, v.1 ∉ S) : lam1S LL S F ≤ 0 := by sorry
