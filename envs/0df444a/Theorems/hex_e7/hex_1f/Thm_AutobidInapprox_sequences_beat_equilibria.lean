-- Prove2me | Theorems.hex_e7.hex_1f.Thm_AutobidInapprox_sequences_beat_equilibria
-- name    : AutobidInapprox.sequences_beat_equilibria
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:57:53.406744+00:00
-- url     : https://prove2.me/theorems/e71fcda6-26dc-5537-9011-c8aefb76a02e
-- title:
--   Exact-RoS second-price sequences can beat every autobidding equilibrium in welfare by a factor approaching 2
-- statement:
--   Fix $0<\varepsilon\le1$ and consider the instance with two autobidders and two items, without reserve prices, with values
--
--   $$
--   v_{0\cdot}=(1,\varepsilon),\qquad v_{1\cdot}=(0,1),\qquad M=\frac{2}{\varepsilon}.
--   $$
--
--   Then:
--
--   1. the instance is valid (nonnegative values, $M\ge1$) and has no reserve prices;
--   2. its optimal welfare is $\mathrm{OPT}=2$ (item $j$ to autobidder $j$);
--   3. **every** autobidding equilibrium $(m,x)$ (Definition 2.1) has welfare exactly $1+\varepsilon$;
--   4. for every horizon $T\ge1$ there is a second-price sequence satisfying the **exact** ($\beta=0$) time-average RoS constraints (Definition 4.1) with average welfare $2$.
--
--   So in this instance the equilibrium welfare is pinned at the price-of-anarchy bound: the best equilibrium is as bad as the worst, and $\mathrm{OPT}/\mathrm{Wel}=2/(1+\varepsilon)\to2$. Exact-RoS sequences nevertheless reach $\mathrm{OPT}$. The sequential benchmark of Section 4 can therefore be strictly larger than the welfare of every autobidding equilibrium, by a factor approaching $2$. Uniform multipliers equal to $1$ are RoS-safe but not maximally paced, and this is what responsiveness (Definition 4.7) is designed to exclude.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.1 (p. 8), Proposition 2.6 (p. 7), Definition 4.1 (pp. 18-19), remark before Theorem 1.8 (p. 6)

import Mathlib
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Second-price sequences can strictly beat every autobidding equilibrium in welfare**
(Definition 2.1, Proposition 2.6 and Definition 4.1, arXiv:2602.09110v1, pp. 7-8, 18-19). For
`0 < ε ≤ 1` consider two autobidders and two items with values `(1, ε)` and `(0, 1)`, cap `M = 2/ε`
and no reserve prices. Every autobidding equilibrium has welfare exactly `1 + ε`, the optimal welfare
is `2`, and for every horizon `T ≥ 1` some second-price sequence satisfying the exact (`β = 0`)
time-average RoS constraints has average welfare `2`. -/
theorem sequences_beat_equilibria (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    let I : Instance (Fin 2) (Fin 2) :=
      { val := ![![1, ε], ![0, 1]], M := 2 / ε, reserve := fun _ => 0, signal := fun _ _ => 0 }
    I.Valid ∧ I.NoReserve ∧ I.optAllocWelfare = 2 ∧
      (∀ m x, I.IsEquilibrium m x → I.welfare x = 1 + ε) ∧
      ∀ T : ℕ, 1 ≤ T → ∃ m x, I.IsSecondPriceSeq T 0 m x ∧ I.seqWelfare T x = 2 := by
  sorry

end AutobidInapprox
