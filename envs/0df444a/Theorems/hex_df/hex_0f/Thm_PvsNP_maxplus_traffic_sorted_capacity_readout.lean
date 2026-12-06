-- Prove2me | Theorems.hex_df.hex_0f.Thm_PvsNP_maxplus_traffic_sorted_capacity_readout
-- name    : PvsNP.maxplus_traffic_sorted_capacity_readout
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T21:22:28.277674+00:00
-- url     : https://prove2.me/theorems/df0fc301-cc5d-5dea-ae18-918c5da95b59
-- title:
--   An exact sorted-capacity formula for the max-plus traffic height
-- statement:
--   Let $H_0$ be any integer height on the integer line. At step $t$ use a spatially uniform integer capacity $C_t$ and set $H_{t+1}(i)=\max(H_t(i-1),H_t(i+1)-C_t)$. Let $C_{(1)}\le\cdots\le C_{(T)}$ be the sorted capacities from the first $T$ steps. Then the exact height is
--
--   $$
--   H_T(i)=\max_{0\le r\le T}\left[H_0(i+2r-T)-\sum_{j=1}^r C_{(j)}\right].
--   $$
--
--   A capacity histogram determines the costs in this formula. The chronological order of capacities has no effect on the final height.
-- source:
--   Original varying-capacity extension of the max-plus height transform. Constant-capacity background: Nishinari and Takahashi, Analytical properties of ultradiscrete Burgers equation and rule-184 cellular automaton (1998), https://doi.org/10.1088/0305-4470/31/24/006.

import Mathlib

set_option autoImplicit false

theorem PvsNP.maxplus_traffic_sorted_capacity_readout (initial : ℤ → ℤ) (capacity : List ℤ) (i : ℤ) :
    let height := capacity.foldr
      (fun c (h : ℤ → ℤ) j => max (h (j-1)) (h (j+1)-c)) initial
    let score := fun r : ℕ =>
      initial (i + 2 * (r : ℤ) - (capacity.length : ℤ)) -
        ((capacity.mergeSort (· ≤ ·)).take r).sum
    (∀ r ≤ capacity.length, score r ≤ height i) ∧
    (∃ r ≤ capacity.length, score r = height i) := by sorry
