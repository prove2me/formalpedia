-- Prove2me | Theorems.hex_f6.hex_a3.Thm_AutobidInapprox_equilibria_seq
-- name    : AutobidInapprox.equilibria_seq
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:29:57.222832+00:00
-- url     : https://prove2.me/theorems/f6a35d78-75a2-5e11-966a-60f1a17bc76e
-- title:
--   A sequence of (possibly different) equilibria is a second-price sequence
-- statement:
--   Let $I$ be an instance of parallel second-price auctions without reserve prices and with a nonempty set $N$ of autobidders, and let $T\ge1$. Suppose that in every round $t=1,\dots,T$ the pair $(m^{(t)},x^{(t)})$ is an autobidding equilibrium (Definition 2.1); different rounds may use different equilibria. Then $(m^{(t)},x^{(t)})_{t=1}^{T}$ is a second-price sequence satisfying the exact ($\beta=0$) time-average RoS constraints (Definition 4.1):
--
--   1. in each round, $m^{(t)}\in[1,M]^N$, $x^{(t)}\in[0,1]^{N\times S}$, only highest bidders win, and every item is fully allocated;
--   2. for every autobidder $i$,
--   $$
--   \frac1T\sum_{t=1}^{T}\sum_jx^{(t)}_{ij}v_{ij}\ \ge\ \frac1T\sum_{t=1}^{T}\sum_jx^{(t)}_{ij}p^{(t)}_j .
--   $$
--
--   This generalizes the observation in the proof of Theorem 4.5 (p. 33) that a single equilibrium satisfies the preconditions of Definition 4.1. In particular, every time-average of equilibrium outcomes is achievable by a second-price sequence.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.1 (p. 8), Definition 4.1 (pp. 18-19), proof of Theorem 4.5 (p. 33)

import Mathlib
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical

namespace AutobidInapprox
/-- **A sequence of equilibria is a second-price sequence** (Definition 4.1 and the proof of
Theorem 4.5, arXiv:2602.09110v1, pp. 18-19, 33). On an instance without reserve prices and with at
least one autobidder, if `T ≥ 1` and in every round `t = 1, …, T` the pair `(m^{(t)}, x^{(t)})` is an
autobidding equilibrium (possibly a different one in each round), then `(m^{(t)}, x^{(t)})_{t=1}^T`
is a second-price sequence satisfying the exact (`β = 0`) time-average RoS constraints. -/
theorem equilibria_seq {N S : Type} [Fintype N] [Fintype S] [Nonempty N] (I : Instance N S)
    (hNR : I.NoReserve) (T : ℕ) (hT : 1 ≤ T) (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ)
    (h : ∀ t ∈ Finset.Icc 1 T, I.IsEquilibrium (m t) (x t)) :
    I.IsSecondPriceSeq T 0 m x := by
  sorry

end AutobidInapprox
