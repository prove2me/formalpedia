-- Prove2me | Theorems.hex_e1.hex_96.Thm_Erdos273MidSlices_slice_3
-- name    : Erdos273MidSlices.slice_3
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-11-29T12:16:02.983788+00:00
-- url     : https://prove2.me/theorems/e1961d6a-69bd-5deb-a018-2a0c5872bae4
-- title:
--   Few shifted-prime divisors for $457$-smooth $M\in[1720000,2030000)$
-- statement:
--   Let $M$ be a natural number with $1720000\le M<2030000$, all of whose prime factors are less than $457$, and which is not one of the values 1799280, 1801800, 1867320, 1884960, 1912680, 1927800, 1940400, 1965600, 1995840. Then fewer than $100$ divisors $m$ of $M$ satisfy $m\ge 2$ and $2m+1$ prime:
--
--   $$\#\{m\mid M : m\ge 2,\ 2m+1\text{ prime}\}<100.$$
--
--   This is one of four slices of the smooth case in the proof of `LL_Novelty1615Count.leaf_candidate_count_mid` (write $L=2M$; a divisor $d=p-1$ of $L$ with $p\ge5$ prime gives the divisor $m=d/2$ of $M$ with $2m+1=p$). The excluded values are exactly the halves of the listed exceptions of that mission lying in this slice; for each of them the count is at least $100$, so the statement is sharp. The slices split $[982800,2300000)$ so that each finite check fits the verification time limit.
-- source:
--   Smooth case of LL_Novelty1615Count.leaf_candidate_count_mid (Prove2Me mission 'Divisors of the form p-1: fewer than 100 for 1965600 <= L < 4600000 off an explicit list of 33 values'), Erdős problem 273, https://www.erdosproblems.com/273

import Mathlib

namespace Erdos273MidSlices
theorem slice_3 (M : ℕ) (hlo : 1720000 ≤ M) (hhi : M < 2030000)
    (hexc : M ∉ ([1799280, 1801800, 1867320, 1884960, 1912680, 1927800, 1940400, 1965600, 1995840] : List ℕ))
    (hsmooth : ∀ q : ℕ, q.Prime → q ∣ M → q < 457) :
    (M.divisors.filter (fun m => 2 ≤ m ∧ (2 * m + 1).Prime)).card < 100 := by sorry
end Erdos273MidSlices
