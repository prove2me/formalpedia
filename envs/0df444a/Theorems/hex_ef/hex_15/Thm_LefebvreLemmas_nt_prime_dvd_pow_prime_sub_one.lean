-- Prove2me | Theorems.hex_ef.hex_15.Thm_LefebvreLemmas_nt_prime_dvd_pow_prime_sub_one
-- name    : LefebvreLemmas.nt_prime_dvd_pow_prime_sub_one
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T06:49:00.173208+00:00
-- url     : https://prove2.me/theorems/ef155db6-d240-5474-b968-9d3ff6525143
-- title:
--   Prime dvd pow prime sub one
-- statement:
--   Let $p, q$ be primes and $a \in \mathbb{Z}$ with $q \mid a^p - 1$ and $q \nmid a - 1$. Then $q \equiv 1 \pmod p$.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas

/-- **Prime divisors of `aᵖ - 1`.** If `p, q` are primes, `q ∣ aᵖ - 1` and `q ∤ a - 1` for an integer `a`, then `q ≡ 1 (mod p)`. -/
theorem nt_prime_dvd_pow_prime_sub_one (p q : ℕ) (a : ℤ) (hp : p.Prime) (hq : q.Prime) (h : (q : ℤ) ∣ a ^ p - 1)
    (h1 : ¬ (q : ℤ) ∣ a - 1) : q % p = 1 := by
  sorry

end LefebvreLemmas
