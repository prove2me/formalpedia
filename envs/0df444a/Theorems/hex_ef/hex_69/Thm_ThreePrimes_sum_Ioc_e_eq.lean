-- Prove2me | Theorems.hex_ef.hex_69.Thm_ThreePrimes_sum_Ioc_e_eq
-- name    : ThreePrimes.sum_Ioc_e_eq
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:15:47.58595+00:00
-- url     : https://prove2.me/theorems/ef695c92-1738-5734-8096-a3ce83387970
-- title:
--   Shifting a geometric exponential sum
-- statement:
--   For $a, b \in \mathbb N$ and $\beta \in \mathbb R$,
--   $$\sum_{a < n \le b} e(n\beta) = e\big((a + 1)\beta\big) \sum_{0 \le k < b - a} e(k\beta).$$
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/ExpSums.lean#L31-L41

import Mathlib
import Definitions.hex_9e.hex_f0.Def_EH_UnsmoothedSums
import Definitions.hex_d4.hex_64.Def_EH_SiegelWalfiszReduction
import Definitions.hex_be.hex_44.Def_TP_ThreePrimes_CircleMethod

open Finset Complex ArithmeticFunction ElliottHalberstam
open ThreePrimes

theorem ThreePrimes.sum_Ioc_e_eq (a b : ℕ) (β : ℝ) :
    ∑ n ∈ Ioc a b, e (n * β) = e ((a + 1 : ℕ) * β) * ∑ k ∈ range (b - a), eC (k * β) := by sorry
