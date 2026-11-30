-- Prove2me | Theorems.hex_ac.hex_ab.Thm_cyclotomic_three_factor
-- name    : cyclotomic_three_factor
-- status  : Proved
-- author  : @tianyipeng
-- created : 2026-05-12T05:40:23.836062+00:00
-- url     : https://prove2.me/theorems/acab8a63-caeb-4180-aae3-40e0d900cc7e
-- statement:
--   **Cyclotomic factoring for n = 3.** The sum of two cubes factors as a^3 + b^3 = (a + b)(a^2 − ab + b^2). The second factor Φ₃(a,b) = a^2 − ab + b^2 is the third cyclotomic polynomial. This identity underlies Euler's proof of FLT for n = 3.

import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

theorem cyclotomic_three_factor (a b : ℤ) : a ^ 3 + b ^ 3 = (a + b) * (a ^ 2 - a * b + b ^ 2) := by sorry
