-- Prove2me | Theorems.hex_fe.hex_c5.Thm_RamareSaouter2003_prime_interval_nat_ladder_c04535
-- name    : RamareSaouter2003.prime_interval_nat_ladder_c04535
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-10-12T10:44:20.649994+00:00
-- url     : https://prove2.me/theorems/fec53ca8-9405-4988-8751-4d594cf809ae
-- title:
--   Short prime intervals, ladder chunk 4535 of 8766
-- statement:
--   For every natural number $n$ with
--
--   $$
--   833736166209073 < n \le 836096706893449,
--   $$
--
--   there is a prime $p$ with
--
--   $$
--   n\left(1-\frac{1}{28{,}314{,}000}\right) < p < n.
--   $$
--
--   Role: chunk 4535 of 8766 (group 91 of 176) of the finite range 10726905041 < n <= 10^20 of the parent `RamareSaouter2003.prime_interval_finite_range_nat_strict_upper`; consecutive chunks meet end to end.
--
--   **Formalization Note** The statement is the parent's natural-number form (`RamareSaouter2003.prime_interval_finite_range_nat_strict_upper`) restricted to the given range; the endpoints are primes of the certificate ladder.
-- source:
--   Olivier Ramare and Yannick Saouter, Short effective intervals containing primes, Journal of Number Theory 98 (2003), pp. 10-33, Theorem 3 and Section 7 (computational range), https://ramare-olivier.github.io/Maths/gap.pdf (the source of the parent node). Finite verification of the range 10726905041 < n <= 10^20 by a ladder of primes certified with Pocklington's criterion (H. C. Pocklington, Proc. Cambridge Philos. Soc. 18 (1914), 29-30)

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic

namespace RamareSaouter2003

theorem prime_interval_nat_ladder_c04535 (n : Nat)
    (hn : 833736166209073 < n) (hupper : n <= 836096706893449) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by sorry

end RamareSaouter2003
