-- Prove2me | Theorems.hex_df.hex_9c.Thm_BoundedRandDistortion_fact_2_7_star
-- name    : BoundedRandDistortion.fact_2_7_star
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:12:28.085699+00:00
-- url     : https://prove2.me/theorems/df9cf173-40ca-548f-be8a-fa9d8f843800
-- title:
--   Fact 2.7 — the distribution of $2d(i^*,v)$
-- statement:
--   For every biased metric and every $t\ge0$: $\Pr_{v\sim V}[2d(i^*,v)\le t]=s_{\forall i\succ j,\,x_i-x_j\le t}$.
--
--   Differences from the source: none.
-- source:
--   arXiv:2602.08871v2, Fact 2.7, p. 8 (PDF 10)

import Definitions.hex_87.hex_2d.Def_BoundedRandDistortion_BiasedVector

set_option autoImplicit false

open scoped Classical BigOperators

namespace BoundedRandDistortion

/-- Fact 2.7 (PDF p. 10). For the biased metric induced by `x` and every `t ≥ 0`:
`Pr_{v∼V}[2 d(i*,v) ≤ t] = s_{∀ i ≻ j, x_i − x_j ≤ t}`. -/
theorem fact_2_7_star {V C : Type*} [Fintype V] [Fintype C] [Nonempty V]
    (E : Election V C) (B : BiasedVector C) (t : ℝ) (ht : 0 ≤ t) :
    voterFrac V (fun v => 2 * dStar E B v ≤ t) =
      voterFrac V (fun v => ∀ i j, E.prefers v i j → B.x i - B.x j ≤ t) := by sorry

end BoundedRandDistortion
