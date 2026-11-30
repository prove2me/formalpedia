-- Prove2me | Theorems.hex_ea.hex_e0.Thm_GlobalTheory_CompanionTheory_DivisorCount_card_divisors_sq_le_strong
-- name    : GlobalTheory.CompanionTheory.DivisorCount.card_divisors_sq_le_strong
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:21:30.436537+00:00
-- url     : https://prove2.me/theorems/eae063fb-7c94-46ed-80bd-02e6ec034804
-- title:
--   Divisor Count: card divisors sq le strong
-- statement:
--   The Divisor Count construction uses the card divisors sq le strong property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CardDivisorsSqLeTwoMul.lean#L22-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CardDivisorsSqLeTwoMul.lean#L22-L64

import Mathlib
import Definitions.hex_7f.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CardDivisorsSqLeTwoMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DivisorCount

theorem GlobalTheory.CompanionTheory.DivisorCount.card_divisors_sq_le_strong (n : ℕ) :
    (n ^ 2).divisors.card ≤ 2 * n ∧ (Odd n → (n ^ 2).divisors.card ≤ n) := by sorry
