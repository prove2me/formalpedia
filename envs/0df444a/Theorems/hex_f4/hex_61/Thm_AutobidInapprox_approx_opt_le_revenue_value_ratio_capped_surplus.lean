-- Prove2me | Theorems.hex_f4.hex_61.Thm_AutobidInapprox_approx_opt_le_revenue_value_ratio_capped_surplus
-- name    : AutobidInapprox.approx_opt_le_revenue_value_ratio_capped_surplus
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T12:06:10.991633+00:00
-- url     : https://prove2.me/theorems/f461b4e1-868f-57c6-a888-2a6ce4767b0e
-- title:
--   Value ratio $\rho$, approximate: $\rho\,\mathrm{Wel}(y)\le(2\rho-1+\beta)\mathrm{Rev}+\rho\,\mathrm{cs}+\beta(3\rho-2+2\beta)\mathrm{nc}$
-- statement:
--   This result is the approximate-equilibrium revenue guarantee with parameter $\rho$, refined by the surplus of the autobidders at the cap.
--
--   **Setting.** Let $(m,x)$ be a $\beta$-approximate autobidding equilibrium (Definition 2.5) with $0\le\beta\le1$ on a valid instance without reserve prices whose values on every item are within a factor $\rho\ge1$ ($v_{i'j}\le\rho\,v_{ij}$ whenever $v_{ij}>0$), and let $y$ be any allocation. Write $h_{ij}$ for the highest competing bid, and define:
--
--   1. the capped surplus $\displaystyle\mathrm{cs}=\sum_{i:\,m_i=M}\sum_jx_{ij}(v_{ij}-h_{ij})$;
--   2. the uncapped payments $\displaystyle\mathrm{nc}=\sum_{i:\,m_i\ne M}\sum_jx_{ij}h_{ij}$.
--
--   **Claim.**
--
--   $$
--   \rho\,\mathrm{Wel}(y)\le(2\rho-1+\beta)\,\mathrm{Rev}(m,x)+\rho\,\mathrm{cs}+\beta(3\rho-2+2\beta)\,\mathrm{nc}.
--   $$
--
--   At $\beta=0$ it is the exact bound $\rho\,\mathrm{OPT}\le(2\rho-1)\,\mathrm{Rev}+\rho\,\mathrm{cs}$.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.5 (p. 8), Proposition 2.6 (p. 9) and its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Revenue guarantee up to the capped surplus for approximate equilibria, value ratio version**
(Definition 2.5, p. 8, and the argument of Proposition 2.6, p. 9, with its proof in Section A.1,
p. 26, of arXiv:2602.09110v1). Let `(m, x)` be a `β`-approximate autobidding equilibrium with
`0 ≤ β ≤ 1` on a valid instance without reserve prices whose values on every item are within a factor `ρ ≥ 1` (`v_{i'j} ≤ ρ v_{ij}` whenever `v_{ij} > 0`), and let `y` be any allocation. With
`cs = Σ_{i : m_i = M} Σ_j x_{ij} (v_{ij} - h_{ij})` and `nc = Σ_{i : m_i ≠ M} Σ_j x_{ij} h_{ij}`
(`h` = highest competing bid),
`ρ · Wel(y) ≤ (2ρ - 1 + β) · Rev(m, x) + ρ · cs + β (3ρ - 2 + 2β) · nc`. -/
theorem approx_opt_le_revenue_value_ratio_capped_surplus {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hV : I.Valid) (hNR : I.NoReserve) (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (m : N → ℝ) (x y : N → S → ℝ) (heq : I.IsApproxEquilibrium β m x) (hy : IsAllocation y)
    (ρ : ℝ) (hρ1 : 1 ≤ ρ) (hρ : ∀ i i' j, 0 < I.val i j → I.val i' j ≤ ρ * I.val i j) :
    ρ * I.welfare y ≤
      (2 * ρ - 1 + β) * I.revenue m x +
        ρ * ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.highestOther m i j) else 0) +
        β * (3 * ρ - 2 + 2 * β) * ∑ i, (if m i = I.M then 0 else ∑ j, x i j * I.highestOther m i j) := by
  sorry

end AutobidInapprox
