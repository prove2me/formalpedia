-- Prove2me | Theorems.hex_f9.hex_a9.Thm_AutobidInapprox_seq_welfare_loss_le_inefficient_revenue
-- name    : AutobidInapprox.seq_welfare_loss_le_inefficient_revenue
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T10:00:41.417833+00:00
-- url     : https://prove2.me/theorems/f9a9505f-9a84-5e59-aad5-a08cefd91ed6
-- title:
--   Sequence welfare loss is at most the average revenue from inefficiently sold shares
-- statement:
--   This is the sequence analogue of the sharpened welfare-loss accounting behind Proposition 2.6, in the setting of Definition 4.1.
--
--   Consider an instance with a finite nonempty set $N$ of autobidders, a finite set $S$ of items and nonnegative values $v_{ij}\ge0$. For each item $j$, let $v^\star_j=\max_{i'}v_{i'j}$. Let $(m^{(t)},x^{(t)})_{t=1}^T$ be an auction sequence with $T\ge1$ (Items 1–3 of Definition 4.1): multipliers in $[1,M]$, winners holding top bids, and every item fully allocated in every round. Write $p^{(t)}_{ij}=\max_{i'\ne i}m^{(t)}_{i'}v_{i'j}$ for the second price faced by $i$ in round $t$. Then
--
--   $$
--   \sup_{x^\ast}\mathrm{Wel}(x^\ast)-\frac1T\sum_{t=1}^T\mathrm{Wel}(x^{(t)})\;\le\;\frac1T\sum_{t=1}^T\ \sum_{i\in N}\sum_{j:\,v_{ij}<v^\star_j}x^{(t)}_{ij}\,p^{(t)}_{ij}.
--   $$
--
--   That is, the average welfare loss of the sequence is covered by the average revenue collected on inefficiently sold item shares. The bound needs no RoS condition at all, so it holds for every sequence satisfying Items 1–3, whatever the slack $\beta$ in the time-average RoS constraint.
--
--   Since prices are nonnegative, it implies the sequence form $\mathrm{OPT}-\overline{\mathrm{Wel}}_T\le\overline{\mathrm{Rev}}_T$ of Proposition 2.6.
--
--   **Formalization Note** $p^{(t)}_{ij}$ is `highestOther (m t) i j`, which is the price used in `seqRevenue`.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 4.1 (pp. 18-19) with Proposition 2.6 (p. 9) and its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical

namespace AutobidInapprox

/-- **For sequences, welfare loss is paid for by the revenue of inefficiently sold items**
(Definition 4.1, arXiv:2602.09110v1, pp. 18-19, with the accounting of Proposition 2.6, p. 9, and
Section A.1, p. 26). For an auction sequence of `T ≥ 1` rounds (Items 1-3 of Definition 4.1) on an
instance with nonnegative values, the gap `sup_{x*} Wel(x*) - (1/T) Σ_t Wel(x^{(t)})` is at most the
average, over rounds, of the second-price revenue collected on the shares `x^{(t)}_{ij}` won by
autobidders whose value `v_{ij}` is strictly below the item's top value `max_{i'} v_{i'j}`. -/
theorem seq_welfare_loss_le_inefficient_revenue {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (T : ℕ) (hT : 1 ≤ T)
    (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) (hauc : I.IsAuctionSeq T m x) :
    I.optAllocWelfare - I.seqWelfare T x ≤
      (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑ i, ∑ j,
        (if I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
          then x t i j * I.highestOther (m t) i j else 0) := by
  sorry

end AutobidInapprox
