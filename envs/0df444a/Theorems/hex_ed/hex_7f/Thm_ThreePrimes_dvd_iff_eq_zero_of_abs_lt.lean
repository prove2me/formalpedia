-- Prove2me | Theorems.hex_ed.hex_7f.Thm_ThreePrimes_dvd_iff_eq_zero_of_abs_lt
-- name    : ThreePrimes.dvd_iff_eq_zero_of_abs_lt
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:15:35.811895+00:00
-- url     : https://prove2.me/theorems/ed7fb57e-2d4c-5612-89c3-a23e6ca7d3cb
-- title:
--   A multiple of M smaller than M is zero
-- statement:
--   If $k \in \mathbb Z$ and $|k| < M$, then $M \mid k \iff k = 0$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/CircleMethod.lean#L80-L92

import Mathlib
import Definitions.hex_be.hex_44.Def_TP_ThreePrimes_CircleMethod

open Finset Complex ArithmeticFunction
open ThreePrimes

theorem ThreePrimes.dvd_iff_eq_zero_of_abs_lt {M : ℕ} {k : ℤ} (hk : |k| < M) : (M : ℤ) ∣ k ↔ k = 0 := by sorry
