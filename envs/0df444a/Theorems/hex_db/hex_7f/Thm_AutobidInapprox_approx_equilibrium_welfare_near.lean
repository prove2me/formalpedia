-- Prove2me | Theorems.hex_db.hex_7f.Thm_AutobidInapprox_approx_equilibrium_welfare_near
-- name    : AutobidInapprox.approx_equilibrium_welfare_near
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:08:05.712765+00:00
-- url     : https://prove2.me/theorems/db7f3a36-1018-5ec8-89fc-16e778743633
-- title:
--   Small-$\beta$ approximate equilibria have nearly exact-equilibrium welfare
-- statement:
--   Let $I$ be an instance of parallel second-price auctions without reserve prices, with a nonempty set $N$ of autobidders, nonnegative values $v_{ij}\ge0$ and multiplier cap $M\ge1$. Write $\mathrm{Wel}(x)=\sum_{i,j}x_{ij}v_{ij}$ for the liquid welfare of an allocation. For every $\varepsilon>0$ there is $\delta>0$ with the following property. If $0\le\beta\le\delta$ and $(m,x)$ is a $\beta$-approximate autobidding equilibrium (Definition 2.5), then some exact autobidding equilibrium $(m',x')$ (Definition 2.1) satisfies
--
--   $$
--   \big|\mathrm{Wel}(x)-\mathrm{Wel}(x')\big|\le\varepsilon .
--   $$
--
--   In particular, for sufficiently small $\beta$, the welfare of every $\beta$-approximate equilibrium lies in $[W_{\min}-\varepsilon,\,W_{\max}+\varepsilon]$. Here $W_{\min}$ and $W_{\max}$ are the minimal and maximal welfare over exact equilibria. Approximate equilibria with vanishing slack therefore cannot achieve welfare beyond what exact equilibria achieve.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.1 (p. 8), Definition 2.5 (p. 9), liquid welfare (p. 7)

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox
/-- **The welfare of a small-`β` approximate equilibrium is nearly that of an exact equilibrium**
(Definitions 2.1 and 2.5, arXiv:2602.09110v1, pp. 7-9). On an instance without reserve prices, with
at least one autobidder, nonnegative values and cap `M ≥ 1`: for every `ε > 0` there is `δ > 0` such
that for every `β`-approximate autobidding equilibrium `(m, x)` with `0 ≤ β ≤ δ` some exact autobidding
equilibrium `(m', x')` has `|Wel(x) − Wel(x')| ≤ ε`. -/
theorem approx_equilibrium_welfare_near {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hV : I.Valid) (hNR : I.NoReserve) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ β : ℝ, 0 ≤ β → β ≤ δ → ∀ m x, I.IsApproxEquilibrium β m x →
      ∃ m' x', I.IsEquilibrium m' x' ∧ |I.welfare x - I.welfare x'| ≤ ε := by
  sorry

end AutobidInapprox
