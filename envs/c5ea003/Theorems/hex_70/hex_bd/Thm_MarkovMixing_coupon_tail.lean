-- Prove2me | Theorems.hex_70.hex_bd.Thm_MarkovMixing_coupon_tail
-- name    : MarkovMixing.coupon_tail
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-08-21T01:43:54.531514+00:00
-- url     : https://prove2.me/theorems/70bd77ba-3848-4dc5-801b-7cc18264e049
-- title:
--   Proposition 2.4 -- the coupon collector's tail bound
-- statement:
--   For the coupon collector with $n\ge1$ types and any $c>0$: $$\mathbb{P}\{\tau>\lceil n\log n+cn\rceil\}\le e^{-c}.$$ This bound drives the top-to-random shuffle analysis later in the series.
-- source:
--   D. A. Levin, Y. Peres, E. L. Wilmer, Markov Chains and Mixing Times, AMS 2009, https://documents.epfl.ch/groups/i/ip/ipg/www/2013-2014/Random_Walks/markovmixing.pdf, Section 2.2, Proposition 2.4, p. 23

import Definitions.hex_1d.hex_01.Def_mm_classical

namespace MarkovMixing

/-- **Proposition 2.4** (LPW): the coupon collector time exceeds
`⌈n log n + cn⌉` with probability at most `e^{-c}`. -/
theorem coupon_tail (n : ℕ) (hn : 1 ≤ n) (c : ℝ) (hc : 0 < c) :
    couponMissProb n ⌈(n : ℝ) * Real.log n + c * n⌉₊ ≤ Real.exp (-c) := by
  sorry

end MarkovMixing
