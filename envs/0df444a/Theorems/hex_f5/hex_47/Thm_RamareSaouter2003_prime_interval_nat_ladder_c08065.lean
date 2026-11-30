-- Prove2me | Theorems.hex_f5.hex_47.Thm_RamareSaouter2003_prime_interval_nat_ladder_c08065
-- name    : RamareSaouter2003.prime_interval_nat_ladder_c08065
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-10-13T11:02:22.021457+00:00
-- url     : https://prove2.me/theorems/f54799c1-0e07-4fb4-85f3-aa3e5ddb2aac
-- title:
--   Short prime intervals, ladder chunk 8065 of 8766
-- statement:
--   For every natural number $n$ with
--
--   $$
--   17993151982686361487 < n \le 18044096130147886787,
--   $$
--
--   there is a prime $p$ with
--
--   $$
--   n\left(1-\frac{1}{28{,}314{,}000}\right) < p < n.
--   $$
--
--   Role: chunk 8065 of 8766 (group 162 of 176) of the finite range 10726905041 < n <= 10^20 of the parent `RamareSaouter2003.prime_interval_finite_range_nat_strict_upper`; consecutive chunks meet end to end.
--
--   **Formalization Note** The statement is the parent's natural-number form (`RamareSaouter2003.prime_interval_finite_range_nat_strict_upper`) restricted to the given range; the endpoints are primes of the certificate ladder.
-- source:
--   Olivier Ramare and Yannick Saouter, Short effective intervals containing primes, Journal of Number Theory 98 (2003), pp. 10-33, Theorem 3 and Section 7 (computational range), https://ramare-olivier.github.io/Maths/gap.pdf (the source of the parent node). Finite verification of the range 10726905041 < n <= 10^20 by a ladder of primes certified with Pocklington's criterion (H. C. Pocklington, Proc. Cambridge Philos. Soc. 18 (1914), 29-30)

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic

namespace RamareSaouter2003

theorem prime_interval_nat_ladder_c08065 (n : Nat)
    (hn : 17993151982686361487 < n) (hupper : n <= 18044096130147886787) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by sorry

end RamareSaouter2003
