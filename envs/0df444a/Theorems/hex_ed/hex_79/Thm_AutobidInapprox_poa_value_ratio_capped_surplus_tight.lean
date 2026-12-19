-- Prove2me | Theorems.hex_ed.hex_79.Thm_AutobidInapprox_poa_value_ratio_capped_surplus_tight
-- name    : AutobidInapprox.poa_value_ratio_capped_surplus_tight
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T12:17:28.95494+00:00
-- url     : https://prove2.me/theorems/ed79c2ed-5754-5d1d-b51a-fc2d05b1df2c
-- title:
--   Tightness of the capped-surplus value ratio bounds ($\rho\,\mathrm{OPT}=(2\rho-1)\mathrm{Wel}$, $\mathrm{cs}=0$)
-- statement:
--   This result shows that the two capped-surplus bounds with parameter $\rho$ are tight:
--
--   $$
--   \rho\,\mathrm{OPT}+(\rho-1)\,\mathrm{cs}\le(2\rho-1)\,\mathrm{Wel},\qquad \rho\,\mathrm{OPT}\le(2\rho-1)\,\mathrm{Rev}+\rho\,\mathrm{cs}.
--   $$
--
--   Here $\mathrm{cs}$ is the surplus of the autobidders at the cap.
--
--   **Claim.** Let $M$ be a cap and $\rho\in[1,M]$. There is a valid instance without reserve prices, with two autobidders and two items, in which the values on each item are within a factor $\rho$. It has an autobidding equilibrium with
--
--   $$
--   \mathrm{Wel}=\mathrm{Rev}=1,\qquad\mathrm{cs}=0,\qquad\mathrm{OPT}=2-\tfrac1{\rho},
--   $$
--
--   so both bounds hold with equality.
--
--   In the witness, autobidder 1 has values $(1/\rho,\,1-1/\rho)$, autobidder 2 has values $(1,0)$, the multipliers are $m=(\rho,1)$, and autobidder 1 wins both items, paying exactly its value.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.1 Items 4-5 (p. 8), Proposition 2.6 (p. 9) and its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **The capped-surplus value ratio bounds are tight** (Definition 2.1, Items 4-5, p. 8, and
Proposition 2.6, p. 9, with its proof in Section A.1, p. 26, of arXiv:2602.09110v1). For every cap
`M` and every `ρ ∈ [1, M]` there is a valid no-reserve instance with two autobidders and two items,
satisfying the value ratio condition with parameter `ρ`, and an autobidding equilibrium of welfare and
revenue `1`, zero surplus `cs` for the autobidders at the cap, and optimal welfare `2 - 1/ρ`. Hence
both `ρ · OPT + (ρ - 1) · cs ≤ (2ρ - 1) · Wel` and `ρ · OPT ≤ (2ρ - 1) · Rev + ρ · cs` hold with
equality. -/
theorem poa_value_ratio_capped_surplus_tight (M ρ : ℝ) (hρ1 : 1 ≤ ρ) (hρM : ρ ≤ M) :
    ∃ (I : Instance (Fin 2) (Fin 2)) (m : Fin 2 → ℝ) (x : Fin 2 → Fin 2 → ℝ),
      I.M = M ∧ I.Valid ∧ I.NoReserve ∧ I.IsEquilibrium m x ∧
      (∀ i i' j, 0 < I.val i j → I.val i' j ≤ ρ * I.val i j) ∧
      I.welfare x = 1 ∧ I.revenue m x = 1 ∧ I.optAllocWelfare = 2 - 1 / ρ ∧
      ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) = 0 ∧
      ρ * I.optAllocWelfare + (ρ - 1) * ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) = (2 * ρ - 1) * I.welfare x ∧
      ρ * I.optAllocWelfare = (2 * ρ - 1) * I.revenue m x + ρ * ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) := by
  sorry

end AutobidInapprox
