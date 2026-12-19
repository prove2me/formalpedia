-- Prove2me | Theorems.hex_dc.hex_40.Thm_AutobidInapprox_seq_welfare_loss_le_revenue_cap
-- name    : AutobidInapprox.seq_welfare_loss_le_revenue_cap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:48:17.056107+00:00
-- url     : https://prove2.me/theorems/dc409a7c-08ad-54c0-928c-e4aafd44efea
-- title:
--   Sequences: average welfare loss at most $(1-1/M)$ times average revenue
-- statement:
--   Let $I$ be an instance with at least one autobidder, nonnegative values, and multiplier cap $M$. Let $\big(m^{(t)},x^{(t)}\big)_{t=1}^T$ with $T\ge1$ be any sequence of second-price auctions satisfying Items 1–3 of Definition 4.1. That is, in every round:
--
--   1. the multipliers lie in $[1,M]$;
--   2. only highest bidders win;
--   3. every item is fully allocated.
--
--   Then
--
--   $$
--   M\Bigl(\sup_{x^*}\mathrm{Wel}(x^*)-\overline{\mathrm{Wel}}\Bigr)\;\le\;(M-1)\,\overline{\mathrm{Rev}},
--   $$
--
--   where $\overline{\mathrm{Wel}}=\frac1T\sum_t\mathrm{Wel}(x^{(t)})$ and $\overline{\mathrm{Rev}}=\frac1T\sum_t\sum_{i,j}x^{(t)}_{ij}p^{(t)}_j$ are the average welfare and revenue of the sequence.
--
--   No RoS constraint is needed. The average welfare loss of any such sequence is at most a $(1-1/M)$ fraction of its average revenue. This is the sequence analogue of the equilibrium bound $M(\mathrm{OPT}-\mathrm{Wel})\le(M-1)\mathrm{Rev}$, and it sharpens the cap-free bound $\mathrm{OPT}-\overline{\mathrm{Wel}}\le\overline{\mathrm{Rev}}$.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 4.1 Items 1-3 (pp. 18-19), sequence objectives (p. 19), and the proof of Proposition 2.6 in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Welfare loss of a sequence is at most a `(1 − 1/M)` fraction of its revenue** (the accounting
of Proposition 2.6, arXiv:2602.09110v1, Section A.1, p. 26, applied round by round to Items 1-3 of
Definition 4.1, pp. 18-19, together with the multiplier cap `M`). For any `T ≥ 1` rounds of
second-price auctions with multipliers in `[1, M]` in which only highest bidders win and every item is
fully allocated, on an instance with nonnegative values and at least one autobidder,
`M · (sup_{x*} Wel(x*) − (1/T) Σ_t Wel(x^{(t)})) ≤ (M − 1) · (1/T) Σ_t Rev^{(t)}`. No RoS constraint is
needed. -/
theorem seq_welfare_loss_le_revenue_cap {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (T : ℕ) (hT : 1 ≤ T)
    (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) (hauc : I.IsAuctionSeq T m x) :
    I.M * (I.optAllocWelfare - I.seqWelfare T x) ≤ (I.M - 1) * I.seqRevenue T m x := by
  sorry

end AutobidInapprox
