-- Prove2me | Theorems.hex_ee.hex_91.Thm_ThreePrimes_ram_of_isCoprime
-- name    : ThreePrimes.ram_of_isCoprime
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:15:35.582765+00:00
-- url     : https://prove2.me/theorems/ee9122dc-91f6-5d4b-a785-aa282cb787e5
-- title:
--   Ramanujan sums at arguments coprime to q
-- statement:
--   For $q \ge 1$ and $a \in \mathbb Z$ coprime to $q$, $c_q(a) = \mu(q)$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/Ramanujan.lean#L114-L130

import Mathlib
import Definitions.hex_ae.hex_0b.Def_TP_ThreePrimes_Ramanujan

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
open ThreePrimes

theorem ThreePrimes.ram_of_isCoprime {q : ℕ} (hq : 0 < q) {a : ℤ} (ha : IsCoprime a q) :
    ram q a = ((μ q : ℤ) : ℂ) := by sorry
