-- Prove2me | Theorems.hex_db.hex_88.Thm_AutobidInapprox_seq_welfare_loss_le_revenue_value_ratio
-- name    : AutobidInapprox.seq_welfare_loss_le_revenue_value_ratio
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T09:35:56.735068+00:00
-- url     : https://prove2.me/theorems/db8832e1-439c-5a00-8267-0bb735098a1b
-- title:
--   Sequence welfare loss at most $(1-1/\rho)$ times revenue under per-item value ratio $\rho$
-- statement:
--   Let $I$ be an instance with nonnegative values and at least one autobidder. Suppose that on every item the values are within a factor $\rho\ge1$ of every positive value: $v_{i'j}\le\rho\,v_{ij}$ whenever $v_{ij}>0$. Consider $T\ge1$ rounds of second-price auctions satisfying Items 1–3 of Definition 4.1: multipliers lie in $[1,M]$, only highest bidders win, and every item is fully allocated. Write $\overline{\mathrm{Wel}}$ and $\overline{\mathrm{Rev}}$ for the average welfare and average revenue. Then
--
--   $$
--   \rho\Bigl(\sup_{x^*}\mathrm{Wel}(x^*)-\overline{\mathrm{Wel}}\Bigr)\;\le\;(\rho-1)\,\overline{\mathrm{Rev}} .
--   $$
--
--   No return-on-spend constraint is needed. The average welfare loss is at most a $(1-1/\rho)$ fraction of the average revenue, whatever multipliers are used. In particular, when all positive values on each item coincide ($\rho=1$), every such sequence is optimal on average.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 4.1 Items 1-3 (pp. 18-19), Proposition 2.6 (p. 9) and its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Welfare loss of a sequence under bounded per-item value ratio** (the accounting of
Proposition 2.6, arXiv:2602.09110v1, Section A.1, p. 26, applied round by round to Items 1-3 of
Definition 4.1, pp. 18-19). On an instance with nonnegative values and at least one autobidder whose
values on every item are within a factor `ρ ≥ 1` of every positive value (`v_{i'j} ≤ ρ · v_{ij}`
whenever `v_{ij} > 0`), any `T ≥ 1` rounds of second-price auctions with multipliers in `[1, M]` in
which only highest bidders win and every item is fully allocated satisfy
`ρ · (sup_{x*} Wel(x*) − SeqWel) ≤ (ρ − 1) · SeqRev`. No RoS constraint is needed. -/
theorem seq_welfare_loss_le_revenue_value_ratio {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (T : ℕ) (hT : 1 ≤ T)
    (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) (hauc : I.IsAuctionSeq T m x) (ρ : ℝ) (hρ1 : 1 ≤ ρ)
    (hρ : ∀ i i' j, 0 < I.val i j → I.val i' j ≤ ρ * I.val i j) :
    ρ * (I.optAllocWelfare - I.seqWelfare T x) ≤ (ρ - 1) * I.seqRevenue T m x := by
  sorry

end AutobidInapprox
