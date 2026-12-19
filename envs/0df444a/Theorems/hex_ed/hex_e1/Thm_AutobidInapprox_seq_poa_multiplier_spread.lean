-- Prove2me | Theorems.hex_ed.hex_e1.Thm_AutobidInapprox_seq_poa_multiplier_spread
-- name    : AutobidInapprox.seq_poa_multiplier_spread
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T08:18:12.42185+00:00
-- url     : https://prove2.me/theorems/ede1fb55-718f-588d-bc5f-7df92260d494
-- title:
--   Sequences with multiplier spread $\kappa$ achieve $\mathrm{OPT}/(2-1/\kappa)$ up to RoS slack
-- statement:
--   Let $I$ be an instance with at least one autobidder and nonnegative values. Let $\big(m^{(t)},x^{(t)}\big)_{t=1}^T$ with $T\ge1$ be a second-price sequence satisfying the $\beta$-approximate time-average RoS constraints (Definition 4.1). Suppose that in every round the multipliers have spread at most $\kappa$:
--
--   $$
--   m^{(t)}_i\le\kappa\,m^{(t)}_{i'}\qquad\text{for all autobidders }i,i'\text{ and all rounds }t .
--   $$
--
--   Then
--
--   $$
--   \kappa\cdot\sup_{x^*}\mathrm{Wel}(x^*)\;\le\;(2\kappa-1)\,\overline{\mathrm{Wel}}+(\kappa-1)\,|N|\,\beta,
--   $$
--
--   where $\overline{\mathrm{Wel}}$ is the average welfare of the sequence.
--
--   Learning dynamics that keep the autobidders' multipliers within a bounded ratio of one another therefore achieve average welfare within a factor $2-1/\kappa$ of the optimum, up to the RoS slack. If all autobidders use a common multiplier in every round ($\kappa=1$), the sequence is exactly optimal on average. The hard instances of Section 4 require some autobidders to pace near $1$ while others bid near the cap.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 4.1 (pp. 18-19), sequence welfare (p. 19), Proposition 2.6 (p. 9)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Learning sequences with bounded multiplier spread** (Definition 4.1, arXiv:2602.09110v1,
pp. 18-19, with the accounting of Proposition 2.6, p. 9). Let `T ≥ 1` rounds of second-price
auctions satisfy the `β`-approximate time-average RoS constraints on an instance with nonnegative
values and at least one autobidder, and suppose that in every round the multipliers have spread at most
`κ`: `m^{(t)}_i ≤ κ · m^{(t)}_{i'}` for all autobidders `i, i'`. Then
`κ · sup_{x*} Wel(x*) ≤ (2κ − 1) · SeqWel + (κ − 1) · |N| · β`. -/
theorem seq_poa_multiplier_spread {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (T : ℕ) (β : ℝ)
    (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) (hseq : I.IsSecondPriceSeq T β m x) (κ : ℝ)
    (hκ : ∀ t ∈ Finset.Icc 1 T, ∀ i i', m t i ≤ κ * m t i') :
    κ * I.optAllocWelfare ≤
      (2 * κ - 1) * I.seqWelfare T x + (κ - 1) * (Fintype.card N : ℝ) * β := by
  sorry

end AutobidInapprox
