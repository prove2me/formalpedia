-- Prove2me | Theorems.hex_f0.hex_a4.Thm_Sublemma_OEIS_oeis_a367175
-- name    : Sublemma.OEIS.oeis_a367175
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T12:34:46.694172+00:00
-- url     : https://prove2.me/theorems/f0a4a979-f96c-5ba2-bf3d-45c23679bbb9
-- title:
--   A367175: a(n) = Sum_{d | n} (-1)^[d is prime] * d divides sigma(n) only for seven n
-- statement:
--   # A367175: a(n) = Sum_{d | n} (-1)^[d is prime] * d divides sigma(n) only for seven n
--
--   Source: https://oeis.org/A367175
--
--   A367175 (offset 1): `a(n) = Sum_{d|n} (-1)^[d is prime] * d`, where `[]` denotes the Iverson
--   bracket: 1, -1, -2, 3, -4, 2, -6, 11, 7, 4, -10, 18, …  That is, the divisors of `n` are added,
--   with the prime divisors counted negatively.
--
--   Conjecture (Peter Luschny, Nov 08 2023): `{k : a(k) divides sigma(k)} = {1, 2, 3, 6, 14, 15, 35}`.
--
--   Conventions:
--   - `a n` is an integer: `∑ d ∈ n.divisors, if d is prime then -d else d`.
--   - `sigma(k)` is the sum of the divisors of `k`, written as `∑ d ∈ k.divisors, d` and cast to
--     `ℤ`; divisibility is divisibility in `ℤ`.
--   - `k` ranges over the positive integers (offset 1), and the set equality is stated as an
--     equivalence for every `k ≥ 1`.
-- source:
--   https://oeis.org/A367175

import Mathlib
import Definitions.hex_6b.hex_15.Def_Sublemma_Rem_oeis_a367175

set_option autoImplicit false

open Problem

namespace Sublemma.OEIS
theorem oeis_a367175 :
    ∀ k : ℕ, 0 < k →
      (a k ∣ ((∑ d ∈ k.divisors, d : ℕ) : ℤ) ↔ k ∈ ({1, 2, 3, 6, 14, 15, 35} : Finset ℕ)) := by sorry
end Sublemma.OEIS
