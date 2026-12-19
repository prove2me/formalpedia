-- Prove2me | Theorems.hex_ff.hex_bf.Thm_AutobidInapprox_approx_equilibrium_near_exact
-- name    : AutobidInapprox.approx_equilibrium_near_exact
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:06:56.792645+00:00
-- url     : https://prove2.me/theorems/ffbf167f-7cf3-50d7-b38e-9cc58a45e52c
-- title:
--   Approximate equilibria with small $\beta$ are close to exact equilibria
-- statement:
--   Let $I$ be an instance of parallel second-price auctions without reserve prices, with a nonempty set $N$ of autobidders, nonnegative values $v_{ij}\ge0$ and multiplier cap $M\ge1$. For every $\varepsilon>0$ there is $\delta>0$ with the following property. If $0\le\beta\le\delta$ and $(m,x)$ is a $\beta$-approximate autobidding equilibrium (Definition 2.5), then there is an exact autobidding equilibrium $(m',x')$ (Definition 2.1) with
--
--   $$
--   |m_i-m'_i|\le\varepsilon\quad\text{for all } i\in N,\qquad |x_{ij}-x'_{ij}|\le\varepsilon\quad\text{for all } i\in N,\ j\in S.
--   $$
--
--   Equivalently, the correspondence $\beta\mapsto\{\beta\text{-approximate equilibria}\}$ is upper hemicontinuous at $\beta=0$. Every limit of $\beta_n$-approximate equilibria with $\beta_n\to0$ is an exact equilibrium. Welfare and revenue are continuous, so for small $\beta$ the welfare (and revenue) of every $\beta$-approximate equilibrium is within any prescribed accuracy of the welfare (revenue) of some exact equilibrium. This links the hardness results for approximate equilibria (Section 3, Definition 2.5) with those for exact equilibria.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.1 (p. 8) and Definition 2.5 (p. 9)

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

noncomputable section
open Classical

namespace AutobidInapprox
/-- **Approximate equilibria with small `β` are close to exact equilibria** (Definition 2.5 and
Definition 2.1, arXiv:2602.09110v1, pp. 8-9). On an instance without reserve prices, with at least one
autobidder, nonnegative values and cap `M ≥ 1`: for every `ε > 0` there is `δ > 0` such that every
`β`-approximate autobidding equilibrium with `0 ≤ β ≤ δ` lies within `ε` (in every multiplier and
every allocation entry) of an exact autobidding equilibrium. -/
theorem approx_equilibrium_near_exact {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hV : I.Valid) (hNR : I.NoReserve) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ β : ℝ, 0 ≤ β → β ≤ δ → ∀ m x, I.IsApproxEquilibrium β m x →
      ∃ m' x', I.IsEquilibrium m' x' ∧ (∀ i, |m i - m' i| ≤ ε) ∧
        ∀ i j, |x i j - x' i j| ≤ ε := by
  sorry

end AutobidInapprox
