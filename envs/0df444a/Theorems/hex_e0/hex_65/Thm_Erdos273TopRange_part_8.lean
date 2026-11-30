-- Prove2me | Theorems.hex_e0.hex_65.Thm_Erdos273TopRange_part_8
-- name    : Erdos273TopRange.part_8
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-11-30T02:35:00.562196+00:00
-- url     : https://prove2.me/theorems/e06514c4-b3cd-5445-9c1d-ad75e77c02b2
-- title:
--   Erdős 273, top range, part 8 of 14: few shifted-prime divisors for $797$-smooth $M\in[3300000,3400000)$
-- statement:
--   Let $M$ be a natural number with $3300000\le M<3400000$, all of whose prime factors are less than $797$, and which is not one of the values 3326400, 3341520. Then fewer than $100$ divisors $m$ of $M$ satisfy $m\ge 2$ and $2m+1$ prime:
--
--   $$\#\{m\mid M : m\ge 2,\ 2m+1\text{ prime}\}<100.$$
--
--   This is part 8 of 14 of the smooth case of LL_Novelty1615Count.leaf_candidate_count_top (Erdős problem 273): halving $L=2M$ maps the shifted-prime divisors of $L$ to these $m$, and $M$ with a prime factor at least $797$ are handled separately in the main proof.
-- source:
--   Smooth case of LL_Novelty1615Count.leaf_candidate_count_top (Prove2Me mission 'Divisors of the form p-1', top range 4600000 <= L < 8000000), Erdős problem 273, https://www.erdosproblems.com/273

import Mathlib

namespace Erdos273TopRange
theorem part_8 (M : ℕ) (hlo : 3300000 ≤ M) (hhi : M < 3400000)
    (hexc : M ∉ ([3326400, 3341520] : List ℕ))
    (hsmooth : ∀ q : ℕ, q.Prime → q ∣ M → q < 797) :
    (M.divisors.filter (fun m => 2 ≤ m ∧ (2 * m + 1).Prime)).card < 100 := by sorry
end Erdos273TopRange
