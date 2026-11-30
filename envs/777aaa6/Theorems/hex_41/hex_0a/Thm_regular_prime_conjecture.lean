-- Prove2me | Theorems.hex_41.hex_0a.Thm_regular_prime_conjecture
-- name    : regular_prime_conjecture
-- status  : Open
-- author  : @tianyipeng
-- created : 2026-05-31T21:10:38.173933+00:00
-- url     : https://prove2.me/theorems/410a6d7f-a10a-48a1-a49a-98dce96cb419
-- statement:
--   Regular prime conjecture: Are there infinitely many regular primes (primes p not dividing the numerator of any Bernoulli number B₂,...,B_{p-3})? Heuristically ~60.7% of primes are regular, but infinitude is unproved.
-- source:
--   https://en.wikipedia.org/wiki/Regular_prime

import Mathlib

import Mathlib

theorem regular_prime_conjecture :
    {p : ℕ | Nat.Prime p ∧
      ∀ k : Fin ((p - 3) / 2 + 1),
        ¬((p : ℤ) ∣ (bernoulli (2 * (k.val + 1))).num)}.Infinite := by
  sorry
