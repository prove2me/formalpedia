-- Prove2me | Theorems.hex_e6.hex_66.Thm_Formalism_MainNotions_Inhab_twoPrimeField_mem_level_of_coprime
-- name    : Formalism.MainNotions.Inhab.twoPrimeField_mem_level_of_coprime
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T09:51:57.556474+00:00
-- url     : https://prove2.me/theorems/e6660439-02a0-5998-a1b8-e9bfb9a87333
-- title:
--   Inhab: two Prime Field mem level of coprime
-- statement:
--   The Inhab construction uses the two Prime Field mem level of coprime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TwoPrimeFieldMemLevelOfCoprime.lean#L255-L257
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TwoPrimeFieldMemLevelOfCoprime.lean#L255-L257

import Definitions.hex_49.hex_26.Def_Formalism_SharpRestriction_InertJacobiLevels_PrimeSupply
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_47.hex_0c.Def_Formalism_CyclotomicNorms_IrreducibilityOfGoodTuple
import Definitions.hex_8a.hex_95.Def_Formalism_SharpRestriction_InertJacobiLevels_TwoPrimeFieldMemLevelOfCoprime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.FrobeniusOrbits Formalism.TwoAdicCyclotomicDecomposition NumberField IsDedekindDomain
open scoped Pointwise
variable {R : Ranks} {x eps Cp CT : ℝ} (B : Base R x eps Cp CT)

theorem Formalism.MainNotions.Inhab.twoPrimeField_mem_level_of_coprime (u0 : R.A) (ex : Finset ℕ) {T : ℕ} (h : T ∈ ex) (hc : Nat.Coprime T B.QS) :
    T ∈ (host2 B u0 ex).levelPrimes := by sorry
