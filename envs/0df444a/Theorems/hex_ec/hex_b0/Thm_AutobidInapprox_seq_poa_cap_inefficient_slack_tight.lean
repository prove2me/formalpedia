-- Prove2me | Theorems.hex_ec.hex_b0.Thm_AutobidInapprox_seq_poa_cap_inefficient_slack_tight
-- name    : AutobidInapprox.seq_poa_cap_inefficient_slack_tight
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T14:16:06.158829+00:00
-- url     : https://prove2.me/theorems/ecb0f2a4-f7c2-5c7b-b29c-a6d7962c663f
-- title:
--   Tightness of $M\cdot OPT\le(2M-1)SeqWel+(M-1)\beta k$ for second-price sequences
-- statement:
--   This theorem shows that the inefficient-winner price-of-anarchy bound for second-price sequences cannot be improved.
--
--   Fix a cap $M\ge 1$, a slack $0\le\beta\le 1-\frac1M$ and a horizon $T\ge1$. There exist a valid instance $I$ with two bidders and two items, cap $M$ and no reserve prices, together with a $\beta$-approximate second-price sequence $(m^{(t)},x^{(t)})_{t=1}^T$ (Definition 4.1), such that
--   $$\mathrm{SeqWel}=1-\beta,\qquad \mathrm{OPT}=2-\beta-\tfrac1M,$$
--   and
--   $$M\cdot\mathrm{OPT}=(2M-1)\,\mathrm{SeqWel}+(M-1)\,\beta\,k ,$$
--   where $k$ is the number of inefficient winners, i.e. bidders $i$ that in some round $t\le T$ receive a positive fraction of an item $j$ with $v_{ij}<\max_{i'}v_{i'j}$.
--
--   Hence both the multiplicative factor $(2M-1)/M$ and the additive slack term $(M-1)\beta k/M$ in the bound $M\cdot\mathrm{OPT}\le(2M-1)\mathrm{SeqWel}+(M-1)\beta k$ are attained simultaneously.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 4.1 (pp. 18-19) and Proposition 2.6 (p. 9)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Tightness of the inefficient-winner sequence price-of-anarchy bound** (Definition 4.1,
pp. 18-19, of arXiv:2602.09110v1, with Proposition 2.6, p. 9). For every cap `M ≥ 1`, slack
`0 ≤ β ≤ 1 - 1/M` and horizon `T ≥ 1` there is a valid two-bidder, two-item instance without
reserves and a `β`-approximate second-price sequence for which
`M · OPT = (2M - 1) SeqWel + (M - 1) β k`, where `k` is the number of inefficient winners;
so the bound `seq_poa_cap_inefficient_slack` cannot be improved. -/
theorem seq_poa_cap_inefficient_slack_tight (M β : ℝ) (hM : 1 ≤ M) (hβ0 : 0 ≤ β) (hβM : β ≤ 1 - 1 / M) (T : ℕ)
    (hT : 1 ≤ T) :
    ∃ (I : Instance (Fin 2) (Fin 2)) (m : ℕ → Fin 2 → ℝ) (x : ℕ → Fin 2 → Fin 2 → ℝ),
      I.M = M ∧ I.Valid ∧ I.NoReserve ∧ I.IsSecondPriceSeq T β m x ∧
      I.seqWelfare T x = 1 - β ∧ I.optAllocWelfare = 2 - β - 1 / M ∧
      I.M * I.optAllocWelfare =
        (2 * I.M - 1) * I.seqWelfare T x +
          (I.M - 1) * β * ∑ i, (if ∃ t ∈ Finset.Icc 1 T, ∃ j, 0 < x t i j ∧
            I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j) then 1 else 0) := by
  sorry

end AutobidInapprox
