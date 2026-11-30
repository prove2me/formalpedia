-- Prove2me | Theorems.hex_df.hex_a3.Thm_GlobalTheory_exceptional_primes_finite_card_le
-- name    : GlobalTheory.exceptional_primes_finite_card_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-24T22:29:19.251799+00:00
-- url     : https://prove2.me/theorems/dfa33eb3-4db7-4ed7-87df-45bf6f48e0c8
-- title:
--   Global Theory: exceptional primes finite card le
-- statement:
--   The Global Theory construction uses the exceptional primes finite card le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExceptionalPrimesFiniteCardLe.lean#L8-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExceptionalPrimesFiniteCardLe.lean#L8-L49

import Mathlib
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_db.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExceptionalPrimesFiniteCardLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open GlobalTheory

theorem GlobalTheory.exceptional_primes_finite_card_le (n m : ℕ) (hn : n ≠ 0) (hm : n < m) :
    Set.Finite {ℓ : ℕ | ℓ.Prime ∧ m < ℓ ^ (4 * padicValNat ℓ n)} ∧
      Set.ncard {ℓ : ℕ | ℓ.Prime ∧ m < ℓ ^ (4 * padicValNat ℓ n)} ≤ 3 := by sorry
