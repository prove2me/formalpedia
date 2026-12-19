-- Prove2me | Theorems.hex_f3.hex_66.Thm_AutobidInapprox_welfare_loss_le_revenue_value_ratio_tight
-- name    : AutobidInapprox.welfare_loss_le_revenue_value_ratio_tight
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T09:52:36.810707+00:00
-- url     : https://prove2.me/theorems/f3663b5e-6838-5892-8f4f-822642029c17
-- title:
--   The value-ratio welfare-loss bound $\rho(\mathrm{OPT}-\mathrm{Wel})\le(\rho-1)\mathrm{Rev}$ is tight
-- statement:
--   This result shows that the value-ratio refinement of the welfare-loss bound of Proposition 2.6 cannot be improved.
--
--   Recall the refinement: in an autobidding equilibrium $(m,x)$ of a no-reserve instance, if the positive values for each item differ by a factor at most $\rho\ge 1$ (i.e. $v_{i'j}\le \rho\, v_{ij}$ whenever $v_{ij}>0$), then
--
--   $$
--   \rho\,\bigl(\mathrm{OPT}-\mathrm{Wel}(x)\bigr)\le(\rho-1)\,\mathrm{Rev}(m,x).
--   $$
--
--   **Claim.** For every multiplier cap $M\ge 1$ and every $\rho$ with $1\le\rho\le M$, there is a valid instance with two autobidders and two items such that:
--
--   1. it has no reserves and cap $M$;
--   2. its values satisfy the factor-$\rho$ condition;
--   3. it admits an autobidding equilibrium $(m,x)$ with $\mathrm{Wel}(x)=1$, $\mathrm{Rev}(m,x)=1$ and $\mathrm{OPT}=2-\tfrac1\rho$.
--
--   Consequently,
--
--   $$
--   \rho\,\bigl(\mathrm{OPT}-\mathrm{Wel}(x)\bigr)=\rho-1=(\rho-1)\,\mathrm{Rev}(m,x),
--   $$
--
--   so the inequality holds with equality. In particular, the constant $\tfrac{\rho-1}{\rho}$ in front of the revenue cannot be lowered for any $\rho\in[1,M]$.
--
--   The witness has values $v_{1}=(1/\rho,\;1-1/\rho)$ and $v_{2}=(1,0)$, multipliers $m=(\rho,1)$, and autobidder 1 winning both items at second price.
--
--   **Formalization Note** The instance is built over `Fin 2` with zero reserves and zero signals. `OPT` is the supremum of welfare over all fractional allocations.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.1 (p. 8) and Proposition 2.6 (p. 9) with its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **The value-ratio welfare-loss bound is tight** (Proposition 2.6, p. 9, and its Section A.1
accounting, p. 26, of arXiv:2602.09110v1, specialized as in the value-ratio refinement
`welfare_loss_le_revenue_value_ratio`). For every cap `M` and every `1 ≤ ρ ≤ M` there is a valid
no-reserve instance with two autobidders and two items, whose positive values on each item differ by
a factor at most `ρ`, and an autobidding equilibrium with welfare `1`, revenue `1`, and optimal welfare
`2 - 1/ρ`, so that `ρ (OPT - Wel) = (ρ - 1) Rev` holds with equality. -/
theorem welfare_loss_le_revenue_value_ratio_tight (M ρ : ℝ) (hρ1 : 1 ≤ ρ) (hρM : ρ ≤ M) :
    ∃ (I : Instance (Fin 2) (Fin 2)) (m : Fin 2 → ℝ) (x : Fin 2 → Fin 2 → ℝ),
      I.M = M ∧ I.Valid ∧ I.NoReserve ∧ I.IsEquilibrium m x ∧
      (∀ i i' j, 0 < I.val i j → I.val i' j ≤ ρ * I.val i j) ∧
      I.welfare x = 1 ∧ I.revenue m x = 1 ∧ I.optAllocWelfare = 2 - 1 / ρ ∧
      ρ * (I.optAllocWelfare - I.welfare x) = (ρ - 1) * I.revenue m x := by
  sorry

end AutobidInapprox
