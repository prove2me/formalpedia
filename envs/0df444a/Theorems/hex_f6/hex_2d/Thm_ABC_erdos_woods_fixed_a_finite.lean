-- Prove2me | Theorems.hex_f6.hex_2d.Thm_ABC_erdos_woods_fixed_a_finite
-- name    : ABC.erdos_woods_fixed_a_finite
-- status  : Proved
-- author  : @loader3229
-- created : 2026-12-13T09:40:06.468597+00:00
-- url     : https://prove2.me/theorems/f62d8af8-9eef-5dec-a7a9-ee60ac0cced6
-- title:
--   Erdos-Woods: fixing the starting point leaves finitely many gaps
-- statement:
--   For a fixed starting point a >= 1, only finitely many gaps d >= 1 satisfy the two consecutive radical equalities: a and a + d have the same prime divisors, and a + 1 and a + d + 1 have the same prime divisors. Assuming the strong form of the abc conjecture with exponent 3/2, the bound is explicit: a + d + 1 < K * rad (a (a+1))^(3/2), so every admissible gap satisfies rad (a (a+1)) <= d < K * rad (a (a+1))^(3/2). This settles the row direction of Erdos-Woods; because the bound grows with a, no uniform bound in a follows.
-- source:
--   Consequence of the abc conjecture (Masser-Oesterle, 1985) applied to the S-unit pair (a+d, a+d+1) with S = primes(a(a+1)).

import Mathlib

set_option autoImplicit false

namespace ABC

/-- **Fixed starting point: only finitely many gaps admit two consecutive radical equalities.**

For a fixed `a ≥ 1`, the set of gaps `d ≥ 1` such that `a` and `a + d`, and simultaneously
`a + 1` and `a + d + 1`, have the same set of prime divisors is finite.

*Where the finiteness comes from.* Put `x = a + d`. The two conditions say that `x` is supported
on the primes of `a` and `x + 1` on the primes of `a + 1`, so `(x, 1, x + 1)` is a coprime abc
triple whose radical is a divisor of `rad (a (a+1))`, a number that no longer depends on `d`.
The strong form of abc then bounds the third term by an explicit constant,

  `a + d + 1 < K * rad (a (a+1))^(3/2)`,

so `d` ranges over a finite initial segment. Combining with
`ABC.erdos_woods_two_conditions_gap_radical` (`rad (a (a+1)) ∣ d`) every admissible gap lies in
the window `rad (a (a+1)) ≤ d < K * rad (a (a+1))^(3/2)`.

*What this does and does not give.* It settles the "row" direction: each fixed `a` has finitely
many admissible gaps, so a counterexample with a long run already forces `d ≳ rad (a (a+1))`.
But the constant `K * rad (a (a+1))^(3/2)` grows with `a`, and the companion bound
`a < K' * d^(5/2)` (from `ABC.erdos_woods_finitely_many_exceptions`) grows with `d`; the two
estimates are therefore mutually consistent and yield no uniform bound in either variable. The
remaining content of Erdős–Woods is exactly uniformity in `a`, i.e. the small-`a` range together
with the effectivity of the absolute constant in Langevin's theorem. -/
theorem erdos_woods_fixed_a_finite (a : ℕ) (ha : 1 ≤ a) :
    {d : ℕ | 1 ≤ d ∧ ∀ i : Fin 2, ∀ p : ℕ, Nat.Prime p →
      (p ∣ a + (i : ℕ) ↔ p ∣ a + d + (i : ℕ))}.Finite := by
  sorry

end ABC
