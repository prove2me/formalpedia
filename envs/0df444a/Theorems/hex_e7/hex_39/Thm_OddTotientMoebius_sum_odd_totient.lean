-- Prove2me | Theorems.hex_e7.hex_39.Thm_OddTotientMoebius_sum_odd_totient
-- name    : OddTotientMoebius.sum_odd_totient
-- status  : Proved
-- author  : @studer
-- created : 2026-12-12T19:10:09.350922+00:00
-- url     : https://prove2.me/theorems/e73909e9-b11e-5568-9aa2-9e16d953654d
-- title:
--   Möbius formula for the sum of the odd totients
-- statement:
--   For every nonnegative integer $H$,
--   $$
--   \sum_{\substack{1\le s\le H\\s\text{ odd}}}\varphi(s)
--   =
--   \sum_{\substack{1\le d\le H\\d\text{ odd}}}
--   \mu(d)\left\lfloor\frac{\lfloor H/d\rfloor+1}{2}\right\rfloor^2.
--   $$
--   Here $\varphi$ denotes Euler's totient function and $\mu$ denotes the Möbius function.
-- source:
--   Exact finite identity in Lean handoff P37. Classical Möbius inversion is available in Mathlib as ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.

import Mathlib
open ArithmeticFunction
open scoped BigOperators

theorem OddTotientMoebius.sum_odd_totient (H : ℕ) :
    ∑ s ∈ (Finset.Icc 1 H).filter Odd, (s.totient : ℤ) =
      ∑ d ∈ (Finset.Icc 1 H).filter Odd,
        ArithmeticFunction.moebius d * ((((H / d) + 1) / 2 : ℕ) : ℤ) ^ 2 := by sorry
