-- Prove2me | Theorems.hex_ee.hex_bd.Thm_AutobidInapprox_seq_welfare_loss_le_inefficient_winners_spread_tight
-- name    : AutobidInapprox.seq_welfare_loss_le_inefficient_winners_spread_tight
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T12:40:26.738135+00:00
-- url     : https://prove2.me/theorems/eebdbe5c-9702-5939-980b-ae3d3d124231
-- title:
--   Sequences: the inefficient-winners multiplier spread bound is tight
-- statement:
--   This result shows that the inefficient-winners multiplier spread bound for second-price sequences is tight. That bound reads
--
--   $$
--   \kappa\bigl(\mathrm{OPT}-\overline{\mathrm{Wel}}_T\bigr)\le(\kappa-1)\sum_{i\ \text{inefficient}}\Bigl(\frac1T\sum_{t=1}^T\sum_jx_{t,ij}v_{ij}+\beta\Bigr).
--   $$
--
--   Here an autobidder is *inefficient* if, in some round, it wins a positive fraction of an item for which its value is not the highest.
--
--   **Claim.** Let $M$ be a cap, $\kappa\in[1,M]$, and $T\ge1$. There is a valid instance without reserve prices, with two autobidders and two items, and a second-price sequence of length $T$ satisfying the exact ($\beta=0$) time-average RoS constraints (Definition 4.1), in which the per-round multipliers satisfy $m_{t,i}\le\kappa\,m_{t,i'}$. It has $\overline{\mathrm{Wel}}_T=1$ and $\mathrm{OPT}=2-1/\kappa$, and the bound holds with equality.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 4.1 (p. 18) and the argument of Proposition 2.6 (p. 9) with its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical

namespace AutobidInapprox

/-- **The inefficient-winners multiplier spread bound for second-price sequences is tight** (Definition 4.1,
p. 18, and the argument of Proposition 2.6, p. 9, with its proof in Section A.1, p. 26, of
arXiv:2602.09110v1). For every cap `M`, every `κ ∈ [1, M]` and every horizon `T ≥ 1` there is a
valid no-reserve instance with two autobidders and two items and a second-price sequence of length
`T` satisfying the exact (`β = 0`) time-average RoS constraints and the multiplier spread condition with
parameter `κ`, with average welfare `1` and optimal welfare `2 - 1/κ`, for which
`κ (OPT - SeqWel) = (κ - 1) Σ_{i inefficient} ((1/T) Σ_t Σ_j x_{t,ij} v_{ij} + β)`. -/
theorem seq_welfare_loss_le_inefficient_winners_spread_tight (M κ : ℝ) (h1 : 1 ≤ κ) (hKM : κ ≤ M) (T : ℕ) (hT : 1 ≤ T) :
    ∃ (I : Instance (Fin 2) (Fin 2)) (m : ℕ → Fin 2 → ℝ) (x : ℕ → Fin 2 → Fin 2 → ℝ),
      I.M = M ∧ I.Valid ∧ I.NoReserve ∧ I.IsSecondPriceSeq T 0 m x ∧
      (∀ t ∈ Finset.Icc 1 T, ∀ i i', m t i ≤ κ * m t i') ∧
      I.seqWelfare T x = 1 ∧ I.optAllocWelfare = 2 - 1 / κ ∧
      κ * (I.optAllocWelfare - I.seqWelfare T x) =
        (κ - 1) * ∑ i, (if ∃ t ∈ Finset.Icc 1 T, ∃ j, 0 < x t i j ∧
            I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
          then (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.val i j + 0 else 0) := by
  sorry

end AutobidInapprox
