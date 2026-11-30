-- Prove2me | Theorems.hex_e6.hex_3b.Thm_GlobalTheory_bijective_linearCombination_of_rankAtStalk
-- name    : GlobalTheory.bijective_linearCombination_of_rankAtStalk
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:24:29.956424+00:00
-- url     : https://prove2.me/theorems/e63b5c0a-3345-4eaf-aa49-316acd15e3d7
-- title:
--   Global Theory: bijective linear Combination of rank At Stalk
-- statement:
--   The Global Theory construction uses the bijective linear Combination of rank At Stalk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BijectiveLinearCombinationOfRankAtStalk.lean#L7-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BijectiveLinearCombinationOfRankAtStalk.lean#L7-L39

import Mathlib
import Definitions.hex_09.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveLinearCombinationOfRankAtStalk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Module

theorem GlobalTheory.bijective_linearCombination_of_rankAtStalk :
    ∀ (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Flat R M] (r : ℕ),
      (∀ p : PrimeSpectrum R, Module.rankAtStalk M p = r) → ∀ s : Fin r → M,
      Module.support R (M ⧸ Submodule.span R (Set.range s)) = ∅ →
      Function.Bijective (Fintype.linearCombination R s) := by sorry
