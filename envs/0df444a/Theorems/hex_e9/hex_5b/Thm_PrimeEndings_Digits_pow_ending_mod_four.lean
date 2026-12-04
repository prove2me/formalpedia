-- Prove2me | Theorems.hex_e9.hex_5b.Thm_PrimeEndings_Digits_pow_ending_mod_four
-- name    : PrimeEndings.Digits.pow_ending_mod_four
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-04T12:44:33.68892+00:00
-- url     : https://prove2.me/theorems/e95b9076-bc61-5f63-91e9-e236a0a26660
-- title:
--   The last digit of a power repeats every 4 steps
-- statement:
--   Here $n \bmod 10$ is the last decimal digit of $n$, and $\gcd(p,10)=1$ means $p$ ends in $1,3,7$ or $9$.
--
--   If $\gcd(p,10)=1$, then for every $k\ge 0$
--   $$
--   p^{k}\bmod 10 = p^{\,k \bmod 4}\bmod 10 .
--   $$
--
--   For example $3^k$ ends in $3,9,7,1,3,9,7,1,\dots$ and $7^k$ ends in $7,9,3,1,\dots$, so the last digit of any power is found by dividing the exponent by $4$.
-- source:
--   mfala22ss, notes on prime endings 1, 3, 7, 9 (2026), building on the last-digit sieve of https://github.com/mfala22ss/prime-endings (lean/Solution.lean) and the proved theorem PrimeEndings.survives_iff; classical arithmetic modulo 10 (Euler's theorem, phi(10) = 4)

import Definitions.hex_5b.hex_45.Def_PrimeEndings_Defs
import Mathlib

open PrimeEndings

namespace PrimeEndings.Digits
theorem pow_ending_mod_four {p : ℕ} (hp : Nat.Coprime p 10) (k : ℕ) :
    p ^ k % 10 = p ^ (k % 4) % 10 := by sorry
end PrimeEndings.Digits
