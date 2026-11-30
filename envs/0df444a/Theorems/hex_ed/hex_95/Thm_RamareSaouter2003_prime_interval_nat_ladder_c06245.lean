-- Prove2me | Theorems.hex_ed.hex_95.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06245
-- name    : RamareSaouter2003.prime_interval_nat_ladder_c06245
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-10-12T20:57:15.96278+00:00
-- url     : https://prove2.me/theorems/ed95527c-c620-46a0-a7c9-1ceb8e27c147
-- title:
--   Short prime intervals, ladder chunk 6245 of 8766
-- statement:
--   For every natural number $n$ with
--
--   $$
--   104807465270811047 < n \le 105104194060312079,
--   $$
--
--   there is a prime $p$ with
--
--   $$
--   n\left(1-\frac{1}{28{,}314{,}000}\right) < p < n.
--   $$
--
--   Role: chunk 6245 of 8766 (group 125 of 176) of the finite range 10726905041 < n <= 10^20 of the parent `RamareSaouter2003.prime_interval_finite_range_nat_strict_upper`; consecutive chunks meet end to end.
--
--   **Formalization Note** The statement is the parent's natural-number form (`RamareSaouter2003.prime_interval_finite_range_nat_strict_upper`) restricted to the given range; the endpoints are primes of the certificate ladder.
-- source:
--   Olivier Ramare and Yannick Saouter, Short effective intervals containing primes, Journal of Number Theory 98 (2003), pp. 10-33, Theorem 3 and Section 7 (computational range), https://ramare-olivier.github.io/Maths/gap.pdf (the source of the parent node). Finite verification of the range 10726905041 < n <= 10^20 by a ladder of primes certified with Pocklington's criterion (H. C. Pocklington, Proc. Cambridge Philos. Soc. 18 (1914), 29-30)

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic

namespace RamareSaouter2003

theorem prime_interval_nat_ladder_c06245 (n : Nat)
    (hn : 104807465270811047 < n) (hupper : n <= 105104194060312079) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by sorry

end RamareSaouter2003
