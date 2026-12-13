-- Prove2me | Theorems.hex_ea.hex_92.Thm_ABC_erdos_woods_radical_dvd_gap
-- name    : ABC.erdos_woods_radical_dvd_gap
-- status  : Proved
-- author  : @loader3229
-- created : 2026-12-13T09:19:36.740059+00:00
-- url     : https://prove2.me/theorems/ea927827-6396-58f3-aef8-96d59fe99696
-- title:
--   Erdos-Woods: every prime of the run divides the gap
-- statement:
--   In the radical form of the Erdos-Woods conjecture, if a+i and a+d+i have exactly the same prime divisors for every i < k, then every prime divisor of a+i divides the gap d. Equivalently, the whole run a, a+1, ..., a+k-1 consists of d-smooth integers whose primes all divide d. This isolates the structural (smooth numbers) half of the reduction and shows that the gap must carry the entire radical of the run.
-- source:
--   Erdos-Woods (1981); P. Langevin (1993); standard radical bookkeeping.

import Mathlib

set_option autoImplicit false

namespace ABC

/-- **The radical equality of Erdős–Woods forces the gap to carry the radicals.**

If `a + i` and `a + d + i` have exactly the same prime divisors for all `i < k`, then every
prime divisor of `a + i` divides `d`.  (A prime `p ∣ a + i` divides `a + d + i` by hypothesis,
hence divides the difference `d`.)  Equivalently: the whole run `a, a+1, …, a+k-1` consists of
`d`-smooth integers, all of whose prime divisors are primes of the gap.

This is the structural form of the "smooth numbers" route to Erdős–Woods, isolated as a
reusable lemma.  It is a necessary condition only: `ABC.erdos_woods_smooth_run_vacuous` shows
that smoothness of a run of length `N` holds for every `N` (take `d = (N+1)!`), so this lemma
cannot by itself bound the run length.  The content of the conjecture is the radical equality,
i.e. an `S`-unit condition with `S = primes(d)`. -/
theorem erdos_woods_radical_dvd_gap (k d a : ℕ)
    (h : ∀ i : Fin k, ∀ p : ℕ, Nat.Prime p → (p ∣ a + (i : ℕ) ↔ p ∣ a + d + (i : ℕ))) :
    ∀ i : Fin k, ∀ p : ℕ, Nat.Prime p → p ∣ a + (i : ℕ) → p ∣ d := by
  sorry

end ABC
