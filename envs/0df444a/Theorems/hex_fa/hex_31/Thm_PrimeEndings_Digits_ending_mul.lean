-- Prove2me | Theorems.hex_fa.hex_31.Thm_PrimeEndings_Digits_ending_mul
-- name    : PrimeEndings.Digits.ending_mul
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-04T12:44:34.210482+00:00
-- url     : https://prove2.me/theorems/fa31cd50-a0ba-5ec7-8d57-32d6eff23475
-- title:
--   The last digit of a product depends only on the last digits of the factors
-- statement:
--   For all natural numbers $p$ and $k$,
--   $$
--   pk \bmod 10=\big((p \bmod 10)(k \bmod 10)\big)\bmod 10 .
--   $$
--
--   This is the rule behind the last-digit sieve: multiplying numbers ending in $1,3,7,9$ only ever produces endings $1,3,7,9$, so the products a prime crosses out stay inside the $40\%$ of numbers the sieve works on.
-- source:
--   mfala22ss, notes on prime endings 1, 3, 7, 9 (2026), building on the last-digit sieve of https://github.com/mfala22ss/prime-endings (lean/Solution.lean) and the proved theorem PrimeEndings.survives_iff; classical arithmetic modulo 10 (Euler's theorem, phi(10) = 4)

import Definitions.hex_5b.hex_45.Def_PrimeEndings_Defs
import Mathlib

open PrimeEndings

namespace PrimeEndings.Digits
theorem ending_mul (p k : ℕ) : p * k % 10 = (p % 10) * (k % 10) % 10 := by sorry
end PrimeEndings.Digits
