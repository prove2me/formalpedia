-- Prove2me | Theorems.hex_e6.hex_d8.Thm_UpperTheory_exists_addChar_invariant_iff_finiteField_aut_eq_one
-- name    : UpperTheory.exists_addChar_invariant_iff_finiteField_aut_eq_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:03:57.402478+00:00
-- url     : https://prove2.me/theorems/e6d8b6fa-2ae1-50ef-b345-ce8089bf47ce
-- title:
--   Upper Theory: exists add Char invariant iff finite Field aut eq one
-- statement:
--   The Upper Theory construction uses the exists add Char invariant iff finite Field aut eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/ExistsAddCharInvariantIffFiniteFieldAutEqOne.lean#L4-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/ExistsAddCharInvariantIffFiniteFieldAutEqOne.lean#L4-L46

import Definitions.hex_72.hex_39.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_RecTTransport
import Definitions.hex_c0.hex_1b.Def_Development_AutomorphicArithmetic_WhittakerHecke_ExistsAddCharInvariantIffFiniteFieldAutEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial GlobalTheory.WeilDeligne GlobalTheory.LocGL GlobalTheory.LocLanglands GlobalTheory.GLq

theorem UpperTheory.exists_addChar_invariant_iff_finiteField_aut_eq_one :
    ∀ (K : Type) [Field K] [Finite K] (f : RingAut K), ∃ ψ : Multiplicative K →* ℂˣ, ∀ m : ℤ,
        (∀ x : K, ψ (Multiplicative.ofAdd ((f ^ m) x)) = ψ (Multiplicative.ofAdd x)) ↔ f ^ m = 1 := by sorry
