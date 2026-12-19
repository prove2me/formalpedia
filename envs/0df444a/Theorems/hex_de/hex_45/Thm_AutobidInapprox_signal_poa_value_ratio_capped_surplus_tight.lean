-- Prove2me | Theorems.hex_de.hex_45.Thm_AutobidInapprox_signal_poa_value_ratio_capped_surplus_tight
-- name    : AutobidInapprox.signal_poa_value_ratio_capped_surplus_tight
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T12:22:58.1215+00:00
-- url     : https://prove2.me/theorems/de45a670-84a2-5990-8bfb-6cc5e8886329
-- title:
--   Tightness of the signal capped-surplus value ratio bounds ($\mathrm{cs}=0$)
-- statement:
--   This result shows that the two capped-surplus bounds with parameter $\rho$ under $\gamma$-approximate-signal reserves are tight:
--
--   $$
--   (\rho-\gamma)\,\mathrm{OPT}+(\rho-1)\,\mathrm{cs}\le(2\rho-1-\gamma\rho)\,\mathrm{Wel},\qquad(\rho-\gamma)\,\mathrm{OPT}\le(2\rho-1-\gamma\rho)\,\mathrm{Rev}+\rho(1-\gamma)\,\mathrm{cs}.
--   $$
--
--   Here $\mathrm{cs}$ is the surplus of the autobidders at the cap.
--
--   **Claim.** Let $M$ be a cap, $\rho\in[1,M]$ and $\gamma\in[0,1)$. There is an instance with the following properties.
--
--   1. It has two autobidders and two items, cap $M$, and no item reserve prices.
--   2. Its reserve prices are $\gamma$-approximate signals, and its values on each item are within a factor $\rho$.
--   3. It has a fully allocated autobidding equilibrium with
--
--   $$
--   \mathrm{Wel}=\mathrm{Rev}=\rho-\gamma,\qquad\mathrm{cs}=0,\qquad\mathrm{OPT}=2\rho-1-\gamma\rho.
--   $$
--
--   Hence both bounds hold with equality.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.1 Items 4-5 (p. 8), Definition 3.16 (p. 17) and the bounds discussed on pp. 17-18

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_04.hex_06.Def_AutobidInapprox_Signals

noncomputable section
open Classical

namespace AutobidInapprox

/-- **The capped-surplus value ratio bounds under γ-signal reserves are tight** (Definition 3.16, p. 17,
and the bounds discussed on pp. 17-18 of arXiv:2602.09110v1, with Definition 2.1, Items 4-5, p. 8).
For every cap `M`, every `ρ ∈ [1, M]` and every `γ ∈ [0, 1)` there is an instance with two
autobidders and two items, cap `M`, no item reserve prices, γ-approximate signals as reserve prices
and values on each item within a factor `ρ`, with a fully allocated autobidding equilibrium of welfare and revenue
`ρ − γ`, zero surplus `cs` for the autobidders at the cap, and optimal welfare `2ρ − 1 − γρ`. Hence
`(ρ − γ) · OPT + (ρ − 1) · cs ≤ (2ρ − 1 − γρ) · Wel` and
`(ρ − γ) · OPT ≤ (2ρ − 1 − γρ) · Rev + ρ (1 − γ) · cs` both hold with equality. -/
theorem signal_poa_value_ratio_capped_surplus_tight (M ρ γ : ℝ) (hρ1 : 1 ≤ ρ) (hρM : ρ ≤ M) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ∃ (I : Instance (Fin 2) (Fin 2)) (m : Fin 2 → ℝ) (x : Fin 2 → Fin 2 → ℝ),
      I.M = M ∧ I.Valid ∧ (∀ j, I.reserve j = 0) ∧ I.GammaSignals γ ∧ I.IsEquilibrium m x ∧
      (∀ i i' j, 0 < I.val i j → I.val i' j ≤ ρ * I.val i j) ∧ (∀ j, ∑ i, x i j = 1) ∧
      I.welfare x = ρ - γ ∧ I.revenue m x = ρ - γ ∧
      I.optAllocWelfare = 2 * ρ - 1 - γ * ρ ∧
      ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) = 0 ∧
      (ρ - γ) * I.optAllocWelfare + (ρ - 1) * ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) =
        (2 * ρ - 1 - γ * ρ) * I.welfare x ∧
      (ρ - γ) * I.optAllocWelfare =
        (2 * ρ - 1 - γ * ρ) * I.revenue m x + ρ * (1 - γ) * ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) := by
  sorry

end AutobidInapprox
