-- Prove2me | Theorems.hex_f9.hex_5e.Thm_AutobidInapprox_welfare_loss_le_inefficient_winners_value_ratio_tight
-- name    : AutobidInapprox.welfare_loss_le_inefficient_winners_value_ratio_tight
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T12:37:42.758771+00:00
-- url     : https://prove2.me/theorems/f95e1e74-4c7a-554a-8386-42b5d9abb6ef
-- title:
--   The inefficient-winners value ratio bound $\rho(\mathrm{OPT}-\mathrm{Wel})\le(\rho-1)\,\mathrm{Wel}_{\mathrm{ineff}}$ is tight
-- statement:
--   This result shows that the inefficient-winners welfare-loss bound with parameter $\rho$,
--
--   $$
--   \rho\,(\mathrm{OPT}-\mathrm{Wel})\le(\rho-1)\sum_{i\ \text{inefficient}}\sum_jx_{ij}v_{ij},
--   $$
--
--   is tight. Here an autobidder is *inefficient* if it wins a positive fraction of an item for which its value is not the highest.
--
--   **Claim.** Let $M$ be a cap and $\rho\in[1,M]$. There is a valid instance without reserve prices, with two autobidders and two items, whose values on each item are within a factor $\rho$. It has an autobidding equilibrium with $\mathrm{Wel}=1$ and $\mathrm{OPT}=2-1/\rho$, and the bound above holds with equality.
--
--   In the witness, autobidder 1 has values $(1/\rho,\,1-1/\rho)$, autobidder 2 has values $(1,0)$, and the multipliers are $m=(\rho,1)$. Autobidder 1 wins both items, so it is the only inefficient winner when $\rho>1$, and its welfare is $1$.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.1 (p. 8) and the argument of Proposition 2.6 (p. 9) with its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **The inefficient-winners value ratio bound is tight** (Definition 2.1, p. 8, and the argument of
Proposition 2.6, p. 9, with its proof in Section A.1, p. 26, of arXiv:2602.09110v1). For every cap
`M` and every `ρ ∈ [1, M]` there is a valid no-reserve instance with two autobidders and two items whose
values on each item are within a factor `ρ`, and an autobidding equilibrium of welfare `1` and optimal welfare `2 - 1/ρ`, for
which `ρ (OPT - Wel) = (ρ - 1) Σ_{i inefficient} Σ_j x_{ij} v_{ij}`, where an autobidder is inefficient
if it wins part of an item it does not value most. -/
theorem welfare_loss_le_inefficient_winners_value_ratio_tight (M ρ : ℝ) (hρ1 : 1 ≤ ρ) (hρM : ρ ≤ M) :
    ∃ (I : Instance (Fin 2) (Fin 2)) (m : Fin 2 → ℝ) (x : Fin 2 → Fin 2 → ℝ),
      I.M = M ∧ I.Valid ∧ I.NoReserve ∧ I.IsEquilibrium m x ∧
      (∀ i i' j, 0 < I.val i j → I.val i' j ≤ ρ * I.val i j) ∧
      I.welfare x = 1 ∧ I.optAllocWelfare = 2 - 1 / ρ ∧
      ρ * (I.optAllocWelfare - I.welfare x) =
        (ρ - 1) * ∑ i, (if ∃ j, 0 < x i j ∧
            I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
          then ∑ j, x i j * I.val i j else 0) := by
  sorry

end AutobidInapprox
