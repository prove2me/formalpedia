-- Prove2me | Theorems.hex_ea.hex_9e.Thm_AutobidInapprox_seq_optima_attained
-- name    : AutobidInapprox.seq_optima_attained
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T04:54:32.629289+00:00
-- url     : https://prove2.me/theorems/ea9efa2c-3ab3-5ece-82f3-04325e8ee882
-- title:
--   Optimal second-price sequences of each length exist
-- statement:
--   Let $I$ be an instance of parallel second-price auctions without reserve prices, with a nonempty set $N$ of autobidders, a finite set $S$ of items, nonnegative values $v_{ij}\ge0$ and multiplier cap $M\ge1$. Fix a number of rounds $T\ge1$ and a slack $\beta\ge0$, and let $\mathcal F_{T,\beta}$ be the set of second-price sequences $(m^{(t)},x^{(t)})_{t=1}^{T}$ satisfying the $\beta$-approximate time-average RoS constraints (Definition 4.1): in every round $m^{(t)}\in[1,M]^N$, $x^{(t)}\in[0,1]^{N\times S}$, only highest bidders win and every item is fully allocated, and for every autobidder $i$
--
--   $$
--   \frac1T\sum_{t=1}^{T}\sum_{j\in S}x^{(t)}_{ij}v_{ij}\;\ge\;\frac1T\sum_{t=1}^{T}\sum_{j\in S}x^{(t)}_{ij}p^{(t)}_{j}-\beta,
--   $$
--
--   where $p^{(t)}_j$ is the second-highest bid. Then $\mathcal F_{T,\beta}\neq\emptyset$, and each of the two objectives
--
--   $$
--   \mathrm{Rev}=\frac1T\sum_{t=1}^{T}\sum_{i,j}x^{(t)}_{ij}p^{(t)}_j,\qquad \mathrm{Wel}=\frac1T\sum_{t=1}^{T}\sum_{i,j}x^{(t)}_{ij}v_{ij}
--   $$
--
--   attains both its maximum and its minimum on $\mathcal F_{T,\beta}$.
--
--   This shows that "the optimal" second-price sequence of a given length, the benchmark of Theorem 4.5, is well defined: the optimal revenue (and welfare) of length-$T$ sequences is a maximum, not merely a supremum.
--
--   **Formalization Note** Sequences are functions of $t\in\mathbb N$; only the rounds $t=1,\dots,T$ enter the definitions.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 4.1 (pp. 18-19) and the optimal-revenue benchmark of Theorem 4.5 (pp. 19-20)

import Mathlib
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical

namespace AutobidInapprox
/-- **The optimal second-price sequence of a given length exists** (the benchmark of Theorem 4.5,
arXiv:2602.09110v1, pp. 19-20: "the optimal" revenue among second-price sequences satisfying the
`β`-approximate time-average RoS constraints, Definition 4.1). On an instance without reserve
prices, with at least one autobidder, nonnegative values and cap `M ≥ 1`, for every number of rounds
`T ≥ 1` and every slack `β ≥ 0`, the set of such sequences of length `T` is nonempty, and among them
the average revenue and the average welfare each attain their maximum and their minimum. -/
theorem seq_optima_attained {N S : Type} [Fintype N] [Fintype S] [Nonempty N] (I : Instance N S)
    (hV : I.Valid) (hNR : I.NoReserve) (T : ℕ) (hT : 1 ≤ T) (β : ℝ) (hβ : 0 ≤ β) :
    (∃ m x, I.IsSecondPriceSeq T β m x ∧ ∀ m' x', I.IsSecondPriceSeq T β m' x' →
      I.seqRevenue T m' x' ≤ I.seqRevenue T m x) ∧
    (∃ m x, I.IsSecondPriceSeq T β m x ∧ ∀ m' x', I.IsSecondPriceSeq T β m' x' →
      I.seqRevenue T m x ≤ I.seqRevenue T m' x') ∧
    (∃ m x, I.IsSecondPriceSeq T β m x ∧ ∀ m' x', I.IsSecondPriceSeq T β m' x' →
      I.seqWelfare T x' ≤ I.seqWelfare T x) ∧
    (∃ m x, I.IsSecondPriceSeq T β m x ∧ ∀ m' x', I.IsSecondPriceSeq T β m' x' →
      I.seqWelfare T x ≤ I.seqWelfare T x') := by sorry

end AutobidInapprox
