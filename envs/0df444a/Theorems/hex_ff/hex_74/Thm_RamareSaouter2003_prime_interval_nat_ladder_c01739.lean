-- Prove2me | Theorems.hex_ff.hex_74.Thm_RamareSaouter2003_prime_interval_nat_ladder_c01739
-- name    : RamareSaouter2003.prime_interval_nat_ladder_c01739
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-10-11T10:01:56.469148+00:00
-- url     : https://prove2.me/theorems/ff74bde1-0ae6-4d98-946d-580007237ff1
-- title:
--   Short prime intervals, ladder chunk 1739 of 8766
-- statement:
--   For every natural number $n$ with
--
--   $$
--   645389974997 < n \le 647025113347,
--   $$
--
--   there is a prime $p$ with
--
--   $$
--   n\left(1-\frac{1}{28{,}314{,}000}\right) < p < n.
--   $$
--
--   Role: chunk 1739 of 8766 (group 35 of 176) of the finite range 10726905041 < n <= 10^20 of the parent `RamareSaouter2003.prime_interval_finite_range_nat_strict_upper`; consecutive chunks meet end to end.
--
--   **Formalization Note** The statement is the parent's natural-number form (`RamareSaouter2003.prime_interval_finite_range_nat_strict_upper`) restricted to the given range; the endpoints are primes of the certificate ladder.
-- source:
--   Olivier Ramare and Yannick Saouter, Short effective intervals containing primes, Journal of Number Theory 98 (2003), pp. 10-33, Theorem 3 and Section 7 (computational range), https://ramare-olivier.github.io/Maths/gap.pdf (the source of the parent node). Finite verification of the range 10726905041 < n <= 10^20 by a ladder of primes certified with Pocklington's criterion (H. C. Pocklington, Proc. Cambridge Philos. Soc. 18 (1914), 29-30)

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic

namespace RamareSaouter2003

theorem prime_interval_nat_ladder_c01739 (n : Nat)
    (hn : 645389974997 < n) (hupper : n <= 647025113347) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by sorry

end RamareSaouter2003
