-- Prove2me | Theorems.hex_e3.hex_84.Thm_BOLDSelect_Balance_bold_learns_optimal_rate
-- name    : BOLDSelect.Balance.bold_learns_optimal_rate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T07:55:27.391854+00:00
-- url     : https://prove2.me/theorems/e384586a-c20f-5d97-9dad-709b777f93ea
-- title:
--   BOLD learns the optimal large deviations rate: Gamma^n/n converges to the value of (2)
-- statement:
--   BOLD learns the optimal large deviations rate: its rescaled statistics $\Gamma^n_{x^*,x}/n$ converge almost surely to the optimal value of the static problem (2).
--
--   Let $M>2$ alternatives have sampling distributions $F_x=\mathrm{Fam}_x(\mu_x)$ with distinct means and a unique best alternative $x^*$. Suppose the standing parameter-space convention and Assumptions 1–3 of the source hold. Suppose also:
--
--   1. local non-degeneracy: $\kappa|v-\theta|\le|D_x(v;\theta)|\le L|v-\theta|$ near the diagonal;
--   2. strict monotonicity of $u\mapsto D_x(u;\theta)$ on the effective domain.
--
--   Run BOLD (Figure 1) on independent samples. Then there is an allocation $\alpha$ with $\alpha_x>0$ and $\sum_x\alpha_x=1$, optimal for (2), such that almost surely, for every $x\ne x^*$,
--
--   $$
--   \lim_{n\to\infty}\frac1n\,\Gamma^n_{x^*,x}=\min_{y\ne x^*}\Gamma_y(\alpha)=\max_{\beta}\ \min_{y\ne x^*}\Gamma_y(\beta).
--   $$
--
--   Here $\Gamma^n_{x^*,x}$ is the statistic (11), $\Gamma_y(\beta)$ the pairwise rate (4), and the maximum runs over allocations $\beta\ge0$ with $\sum\beta=1$.
--
--   The source's title result is that BOLD balances the optimal large deviations rates: its statistics (11) are "rescaled, approximate rate functions", and Theorem 4 states that their ratios tend to $1$ (pp. 3372–3375). This theorem identifies the common limit. Each rescaled statistic converges to the exponent $\Gamma(\alpha^*;\mu)$ in (1), the best exponential decay rate of the probability of incorrect selection achievable by any static allocation.
--
--   **Formalization Note** Hypotheses as in `bold_learns_optimal_allocation_of_regular_strict`. The limit is written as the infimum over $y\ne x^*$ of the $[0,\infty]$-valued rates at the optimal allocation $\alpha$. Optimality of $\alpha$ is part of the conclusion, in the same form as elsewhere in the mission.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §2, eqs. (1)-(2), p. 3369; §3, statistic (11), p. 3372; Theorem 4 and the closing sentence of §4 ('BOLD is guaranteed to learn the solution to the large deviations optimality conditions'), p. 3375.

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions

open MeasureTheory ProbabilityTheory Set Finset Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem bold_learns_optimal_rate
    {M : ℕ} (hM : 2 < M) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Fam : Fin M → ℝ → Measure ℝ) (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ))
    (μ : Fin M → ℝ) (hμ : Function.Injective μ)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (a b : Fin M → ℝ) (hH : ∀ x, a x < b x ∧ μ x ∈ Set.Ioo (a x) (b x))
    (Θ : Fin M → Set ℝ) (hΘ : ParameterSpace Fam μ Θ a b)
    (hA1 : Assumption1 Fam a b) (hA2 : Assumption2 Fam a b) (hA3 : Assumption3 Fam)
    (hReg : ∀ x, ∀ q ∈ Θ x, ∃ ρ > 0, ∃ κ > 0, ∃ L : ℝ, ∀ θ v : ℝ, |θ - q| < ρ → |v - q| < ρ →
      κ * |v - θ| ≤ |rateD Fam x v θ| ∧ |rateD Fam x v θ| ≤ L * |v - θ|)
    (hS : ∀ z, ∀ q ∈ Θ z, ∀ u v, (u, q) ∈ effDom Fam z → (v, q) ∈ effDom Fam z → u < v →
      rateD Fam z u q < rateD Fam z v q)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (θ0 : Fin M → ℝ) (hθ0 : ∀ x, θ0 x ∈ Θ x) (X : ℕ → Ω → Fin M)
    (hX : ∀ ω, IsBOLD Fam θ0 (fun x k => W x k ω) (fun n => X n ω)) :
    ∃ α : Fin M → ℝ, (∀ x, 0 < α x) ∧ ∑ x, α x = 1 ∧
      (∀ β : Fin M → ℝ, (∀ x, 0 ≤ β x) → ∑ x, β x = 1 → ∀ x, x ≠ xstar → ∃ y, y ≠ xstar ∧
        (⨅ v ∈ Icc (μ y) (μ xstar), ENNReal.ofReal (β xstar) * rateE Fam xstar v (μ xstar) +
          ENNReal.ofReal (β y) * rateE Fam y v (μ y)) ≤
        (⨅ v ∈ Icc (μ x) (μ xstar), ENNReal.ofReal (α xstar) * rateE Fam xstar v (μ xstar) +
          ENNReal.ofReal (α x) * rateE Fam x v (μ x))) ∧
      ∀ᵐ ω ∂P, ∀ x, x ≠ xstar →
        Tendsto (fun n => gammaRate Fam (sampleCount (fun m => X m ω) n)
            (sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n) xstar x / n) atTop
          (𝓝 (⨅ y ∈ univ.erase xstar, ⨅ v ∈ Icc (μ y) (μ xstar),
            ENNReal.ofReal (α xstar) * rateE Fam xstar v (μ xstar) +
              ENNReal.ofReal (α y) * rateE Fam y v (μ y))) := by sorry

end BOLDSelect.Balance
