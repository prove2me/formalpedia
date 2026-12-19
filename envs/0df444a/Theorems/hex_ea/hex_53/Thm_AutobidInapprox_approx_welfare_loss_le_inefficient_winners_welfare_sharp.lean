-- Prove2me | Theorems.hex_ea.hex_53.Thm_AutobidInapprox_approx_welfare_loss_le_inefficient_winners_welfare_sharp
-- name    : AutobidInapprox.approx_welfare_loss_le_inefficient_winners_welfare_sharp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T13:11:18.211109+00:00
-- url     : https://prove2.me/theorems/ea539829-5624-53d0-a412-9f12b6ad7824
-- title:
--   $(1-\beta)(\mathrm{OPT}-\mathrm{Wel})\le\mathrm{Wel}_{\mathrm{ineff}}$ is sharp as $M\to\infty$
-- statement:
--   This result shows that the welfare-form inefficient-winners bound for approximate autobidding equilibria is sharp in the limit of a large cap.
--
--   The bound concerns a $\beta$-approximate equilibrium. Call an autobidder $i$ *inefficient* if it wins a positive fraction of an item it does not value most. The bound reads
--
--   $$
--   (1-\beta)(\mathrm{OPT}-\mathrm{Wel})\le\sum_{i\ \text{inefficient}}\sum_j x_{ij}v_{ij}.
--   $$
--
--   **Claim.** For every cap $M>1$ and every $\beta\in[0,1)$ there is a valid instance without reserve prices, with two autobidders and two items, together with a $\beta$-approximate autobidding equilibrium $x$, such that
--
--   1. the inefficient winners' welfare equals $(1-\beta)M$;
--   2. $(1-\beta)(\mathrm{OPT}-\mathrm{Wel})=(1-\beta)(M-1+\beta)$.
--
--   The ratio of the left side to the right side of the bound is $(M-1+\beta)/M$, which tends to $1$ as $M\to\infty$. So no constant factor below $1$, uniform in $M$, can be placed in front of the right-hand side.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.5 (p. 9) and the argument of Proposition 2.6 (p. 9) with its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

noncomputable section
open Classical

namespace AutobidInapprox

/-- **The approximate inefficient-winners welfare bound is asymptotically sharp** (Definition 2.5,
p. 9, and the argument of Proposition 2.6, p. 9, with its proof in Section A.1, p. 26, of
arXiv:2602.09110v1). For every cap `M > 1` and every `β ∈ [0, 1)` there is a valid no-reserve
instance with two autobidders and two items and a `β`-approximate autobidding equilibrium `x` in
which the inefficient winners (autobidders winning part of an item they do not value most) collect
welfare `(1 - β) M` while `(1 - β) (OPT - Wel(x)) = (1 - β) (M - 1 + β)`. The ratio of the two sides
of `(1 - β)(OPT - Wel) ≤ Σ_{i inefficient} Σ_j x_{ij} v_{ij}` is `(M - 1 + β)/M → 1` as `M → ∞`. -/
theorem approx_welfare_loss_le_inefficient_winners_welfare_sharp (M β : ℝ) (hM1 : 1 < M)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ∃ (I : Instance (Fin 2) (Fin 2)) (m : Fin 2 → ℝ) (x : Fin 2 → Fin 2 → ℝ),
      I.M = M ∧ I.Valid ∧ I.NoReserve ∧ I.IsApproxEquilibrium β m x ∧
      ∑ i, (if ∃ j, 0 < x i j ∧
          I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
        then ∑ j, x i j * I.val i j else 0) = (1 - β) * M ∧
      (1 - β) * (I.optAllocWelfare - I.welfare x) = (1 - β) * (M - 1 + β) := by
  sorry

end AutobidInapprox
