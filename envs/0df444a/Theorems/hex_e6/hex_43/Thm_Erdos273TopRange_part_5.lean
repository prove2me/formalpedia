-- Prove2me | Theorems.hex_e6.hex_43.Thm_Erdos273TopRange_part_5
-- name    : Erdos273TopRange.part_5
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-11-30T02:35:03.133448+00:00
-- url     : https://prove2.me/theorems/e6430f99-8e49-4610-8d75-12a1a5fb5881
-- title:
--   Erdős 273, top range, part 5 of 14: few shifted-prime divisors for $797$-smooth $M\in[2925000,3050000)$
-- statement:
--   Let $M$ be a natural number with $2925000\le M<3050000$, all of whose prime factors are less than $797$, and which is not one of the values 2948400, 2955960, 2993760, 2998800, 3003000, 3013920, 3024000, 3049200. Then fewer than $100$ divisors $m$ of $M$ satisfy $m\ge 2$ and $2m+1$ prime:
--
--   $$\#\{m\mid M : m\ge 2,\ 2m+1\text{ prime}\}<100.$$
--
--   This is part 5 of 14 of the smooth case of LL_Novelty1615Count.leaf_candidate_count_top (Erdős problem 273): halving $L=2M$ maps the shifted-prime divisors of $L$ to these $m$, and $M$ with a prime factor at least $797$ are handled separately in the main proof.
-- source:
--   Smooth case of LL_Novelty1615Count.leaf_candidate_count_top (Prove2Me mission 'Divisors of the form p-1', top range 4600000 <= L < 8000000), Erdős problem 273, https://www.erdosproblems.com/273

import Mathlib

namespace Erdos273TopRange
theorem part_5 (M : ℕ) (hlo : 2925000 ≤ M) (hhi : M < 3050000)
    (hexc : M ∉ ([2948400, 2955960, 2993760, 2998800, 3003000, 3013920, 3024000, 3049200] : List ℕ))
    (hsmooth : ∀ q : ℕ, q.Prime → q ∣ M → q < 797) :
    (M.divisors.filter (fun m => 2 ≤ m ∧ (2 * m + 1).Prime)).card < 100 := by sorry
end Erdos273TopRange
