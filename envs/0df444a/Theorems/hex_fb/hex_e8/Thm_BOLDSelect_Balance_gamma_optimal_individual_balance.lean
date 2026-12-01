-- Prove2me | Theorems.hex_fb.hex_e8.Thm_BOLDSelect_Balance_gamma_optimal_individual_balance
-- name    : BOLDSelect.Balance.gamma_optimal_individual_balance
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T05:23:31.926413+00:00
-- url     : https://prove2.me/theorems/fbe86782-e8d7-57eb-9e01-8119e5ff05dc
-- title:
--   Gamma families: optimal allocations satisfy the individual balance (6)
-- statement:
--   For gamma sampling distributions, an optimal allocation of problem (2) satisfies the individual balance condition (6).
--
--   Let the alternatives have gamma sampling distributions with known shapes $k_x>0$ and means $\mu_x>0$. Here $F_x(\theta)$ is the gamma law with shape $k_x$ and rate $k_x/\theta$, so that its mean is $\theta$. Let $x^*$ be the unique best alternative: $\mu_x<\mu_{x^*}$ for every $x\ne x^*$. For an allocation $\gamma$ and $x\ne x^*$, the pairwise large-deviations rate (4) is
--
--   $$
--   \Gamma_x(\gamma)=\inf_{v\in[\mu_x,\mu_{x^*}]}\Big\{\gamma_{x^*}I_{x^*}(v;\mu_{x^*})+\gamma_xI_x(v;\mu_x)\Big\}.
--   $$
--
--   Here $I_x$ is the rate function of $F_x$, equal to $k_x\big(\tfrac v\theta-1-\log\tfrac v\theta\big)$ for $v>0$.
--
--   Let $\alpha$ be a positive allocation with $\sum_x\alpha_x=1$ that is optimal among positive allocations. That is, for every positive $\beta$ with $\sum_x\beta_x=1$ and every $x\ne x^*$ there is $y\ne x^*$ with $\Gamma_y(\beta)\le\Gamma_x(\alpha)$. Then all pairwise rates of $\alpha$ coincide:
--
--   $$
--   \Gamma_x(\alpha)=\Gamma_y(\alpha)\qquad\text{for all }x,y\ne x^* .
--   $$
--
--   This is the individual balance condition (6) of Glynn and Juneja (2004), which the source takes as the characterisation of the optimal allocation and which BOLD learns (Theorem 4). Together with the platform's sufficiency result `balance_conditions_optimal`, it shows that for gamma families, including exponential ones ($k_x=1$), condition (6) is necessary for optimality as well as part of a sufficient pair.
--
--   **Formalization Note** The rates are written in $[0,\infty]$ with `rateE` (the rate function as an extended nonnegative real), exactly as in `balance_conditions_optimal`. The family is `Fam x θ = if 0 < θ then gammaMeasure (k x) (k x / θ) else dirac θ`.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §2, problem (2), rates (4), optimality conditions (5)-(6) after Glynn and Juneja (2004), pp. 3370-3371; Theorem 4, p. 3374.

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction

open MeasureTheory ProbabilityTheory Set Finset Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem gamma_optimal_individual_balance {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (k : Fin M → ℝ)
    (hk : ∀ x, 0 < k x)
    (hFam : ∀ x θ, Fam x θ = if 0 < θ then gammaMeasure (k x) (k x / θ) else Measure.dirac θ)
    (μ : Fin M → ℝ) (hμpos : ∀ x, 0 < μ x) (xstar : Fin M)
    (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (α : Fin M → ℝ) (hα : ∀ x, 0 < α x) (hα1 : ∑ x, α x = 1)
    (hopt : ∀ β : Fin M → ℝ, (∀ x, 0 < β x) → ∑ x, β x = 1 → ∀ x, x ≠ xstar →
      ∃ y, y ≠ xstar ∧
        (⨅ v ∈ Icc (μ y) (μ xstar), ENNReal.ofReal (β xstar) * rateE Fam xstar v (μ xstar) +
          ENNReal.ofReal (β y) * rateE Fam y v (μ y)) ≤
        (⨅ v ∈ Icc (μ x) (μ xstar), ENNReal.ofReal (α xstar) * rateE Fam xstar v (μ xstar) +
          ENNReal.ofReal (α x) * rateE Fam x v (μ x))) :
    ∀ x y, x ≠ xstar → y ≠ xstar →
      (⨅ v ∈ Icc (μ x) (μ xstar), ENNReal.ofReal (α xstar) * rateE Fam xstar v (μ xstar) +
          ENNReal.ofReal (α x) * rateE Fam x v (μ x)) =
      (⨅ v ∈ Icc (μ y) (μ xstar), ENNReal.ofReal (α xstar) * rateE Fam xstar v (μ xstar) +
          ENNReal.ofReal (α y) * rateE Fam y v (μ y)) := by sorry

end BOLDSelect.Balance
