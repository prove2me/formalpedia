-- Prove2me | Theorems.hex_ed.hex_44.Thm_GlobalTheory_CompanionTheory_HeckeMult_apply_prime_pow_mul
-- name    : GlobalTheory.CompanionTheory.HeckeMult.apply_prime_pow_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:23:39.350125+00:00
-- url     : https://prove2.me/theorems/ed445d64-9463-42f3-9138-53f5fadd56c0
-- title:
--   Hecke Mult: apply prime pow mul
-- statement:
--   The Hecke Mult construction uses the apply prime pow mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ApplyMulOfCoprime.lean#L7-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ApplyMulOfCoprime.lean#L7-L28

import Mathlib
import Definitions.hex_5b.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ApplyMulOfCoprime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HeckeMult
variable {R : Type*} [CommRing R]

theorem GlobalTheory.CompanionTheory.HeckeMult.apply_prime_pow_mul (a c : ℕ → R) (h1 : a 1 = 1)
    (hcop : ∀ p, p.Prime → ∀ n, 0 < n → ¬ p ∣ n → a (p * n) = a p * a n)
    (hrec : ∀ p, p.Prime → ∀ n, 0 < n → a (p * (p * n)) = a p * a (p * n) - c p * a n)
    {p n : ℕ} (hp : p.Prime) (hn : 0 < n) (hpn : ¬ p ∣ n) (j : ℕ) :
    a (p ^ j * n) = a (p ^ j) * a n := by sorry
