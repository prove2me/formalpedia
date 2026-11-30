-- Prove2me | Theorems.hex_e1.hex_49.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07134
-- name    : RamareSaouter2003.prime_interval_nat_ladder_c07134
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-10-13T04:15:46.347759+00:00
-- url     : https://prove2.me/theorems/e14983d6-e478-47e3-87da-a279b8dca754
-- title:
--   Short prime intervals, ladder chunk 7134 of 8766
-- statement:
--   For every natural number $n$ with
--
--   $$
--   1294061324160156241 < n \le 1297725206181910267,
--   $$
--
--   there is a prime $p$ with
--
--   $$
--   n\left(1-\frac{1}{28{,}314{,}000}\right) < p < n.
--   $$
--
--   Role: chunk 7134 of 8766 (group 143 of 176) of the finite range 10726905041 < n <= 10^20 of the parent `RamareSaouter2003.prime_interval_finite_range_nat_strict_upper`; consecutive chunks meet end to end.
--
--   **Formalization Note** The statement is the parent's natural-number form (`RamareSaouter2003.prime_interval_finite_range_nat_strict_upper`) restricted to the given range; the endpoints are primes of the certificate ladder.
-- source:
--   Olivier Ramare and Yannick Saouter, Short effective intervals containing primes, Journal of Number Theory 98 (2003), pp. 10-33, Theorem 3 and Section 7 (computational range), https://ramare-olivier.github.io/Maths/gap.pdf (the source of the parent node). Finite verification of the range 10726905041 < n <= 10^20 by a ladder of primes certified with Pocklington's criterion (H. C. Pocklington, Proc. Cambridge Philos. Soc. 18 (1914), 29-30)

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic

namespace RamareSaouter2003

theorem prime_interval_nat_ladder_c07134 (n : Nat)
    (hn : 1294061324160156241 < n) (hupper : n <= 1297725206181910267) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by sorry

end RamareSaouter2003
