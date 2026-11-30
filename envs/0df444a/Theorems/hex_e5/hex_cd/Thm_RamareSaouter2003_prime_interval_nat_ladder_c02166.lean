-- Prove2me | Theorems.hex_e5.hex_cd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c02166
-- name    : RamareSaouter2003.prime_interval_nat_ladder_c02166
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-10-11T15:21:57.428374+00:00
-- url     : https://prove2.me/theorems/e5cd01b5-39b1-42d7-be0f-489036ce6653
-- title:
--   Short prime intervals, ladder chunk 2166 of 8766
-- statement:
--   For every natural number $n$ with
--
--   $$
--   1905790758847 < n \le 1910621607871,
--   $$
--
--   there is a prime $p$ with
--
--   $$
--   n\left(1-\frac{1}{28{,}314{,}000}\right) < p < n.
--   $$
--
--   Role: chunk 2166 of 8766 (group 44 of 176) of the finite range 10726905041 < n <= 10^20 of the parent `RamareSaouter2003.prime_interval_finite_range_nat_strict_upper`; consecutive chunks meet end to end.
--
--   **Formalization Note** The statement is the parent's natural-number form (`RamareSaouter2003.prime_interval_finite_range_nat_strict_upper`) restricted to the given range; the endpoints are primes of the certificate ladder.
-- source:
--   Olivier Ramare and Yannick Saouter, Short effective intervals containing primes, Journal of Number Theory 98 (2003), pp. 10-33, Theorem 3 and Section 7 (computational range), https://ramare-olivier.github.io/Maths/gap.pdf (the source of the parent node). Finite verification of the range 10726905041 < n <= 10^20 by a ladder of primes certified with Pocklington's criterion (H. C. Pocklington, Proc. Cambridge Philos. Soc. 18 (1914), 29-30)

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic

namespace RamareSaouter2003

theorem prime_interval_nat_ladder_c02166 (n : Nat)
    (hn : 1905790758847 < n) (hupper : n <= 1910621607871) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by sorry

end RamareSaouter2003
