-- Prove2me | Theorems.hex_e7.hex_d8.Thm_BOLDSelect_Balance_normal_balance_conditions_optimal
-- name    : BOLDSelect.Balance.normal_balance_conditions_optimal
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T03:28:31.710294+00:00
-- url     : https://prove2.me/theorems/e7d8ec2d-2843-5e5d-b9cc-d55c23792b7e
-- title:
--   Normal case: the balance conditions (7)–(8) imply optimality of the allocation
-- statement:
--   For normal sampling distributions, the optimality conditions (7)–(8) of the source are sufficient for optimality of the static allocation problem (2).
--
--   Let alternative $x\in\{1,\dots,M\}$ have normal samples with mean $\mu_x$ and variance $\lambda_x^2>0$. Let $x^*$ be the unique best alternative, so $\mu_x<\mu_{x^*}$ for $x\ne x^*$. For an allocation $\alpha$ with $\alpha_x>0$ and $\sum_x\alpha_x=1$, the rate of the pairwise comparison between $x^*$ and $x$ is
--
--   $$
--   \Gamma_x(\alpha)=\frac{(\mu_x-\mu_{x^*})^2}{2\left(\lambda_{x^*}^2/\alpha_{x^*}+\lambda_x^2/\alpha_x\right)} .
--   $$
--
--   Suppose $\alpha$ satisfies
--
--   1. the total balance condition (7): $\displaystyle\Big(\frac{\alpha_{x^*}}{\lambda_{x^*}}\Big)^2=\sum_{x\ne x^*}\Big(\frac{\alpha_x}{\lambda_x}\Big)^2$;
--   2. the individual balance conditions (8): $\displaystyle\frac{(\mu_x-\mu_{x^*})^2}{\lambda_{x^*}^2/\alpha_{x^*}+\lambda_x^2/\alpha_x}=\frac{(\mu_y-\mu_{x^*})^2}{\lambda_{x^*}^2/\alpha_{x^*}+\lambda_y^2/\alpha_y}$ for all $x,y\ne x^*$.
--
--   Then $\alpha$ solves (2) among positive allocations: for every allocation $\beta$ with $\beta_x>0$ and $\sum_x\beta_x=1$,
--
--   $$
--   \min_{y\ne x^*}\Gamma_y(\beta)\le\min_{x\ne x^*}\Gamma_x(\alpha).
--   $$
--
--   The source states (p. 3371, following Glynn and Juneja 2004) that the KKT conditions of the allocation problem (2) are the balance conditions (5)–(6), which for normal distributions become (7)–(8). This theorem gives the sufficiency half of that characterization: any allocation that BOLD's limit satisfies, namely (7)–(8), is optimal. This is the sense in which "BOLD learns the optimal allocation".
--
--   **Formalization Note** The variances $\lambda_x^2$ are the positive reals `s x`. Both allocations are restricted to strictly positive entries, and the conclusion is stated as: for each $x\ne x^*$ there is $y\ne x^*$ with $\Gamma_y(\beta)\le\Gamma_x(\alpha)$.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §2, problem (2) and equations (4)-(8), pp. 3370-3371 (KKT conditions of (2) are (5)-(6); normal forms (7)-(8), Example 1 of Glynn and Juneja 2004).

import Mathlib

open Finset

namespace BOLDSelect.Balance

theorem normal_balance_conditions_optimal {M : ℕ} (μ s α : Fin M → ℝ) (xstar : Fin M)
    (hs : ∀ x, 0 < s x) (hμ : ∀ x, x ≠ xstar → μ x < μ xstar)
    (hα : ∀ x, 0 < α x) (hα1 : ∑ x, α x = 1)
    (h7 : α xstar ^ 2 / s xstar = ∑ x ∈ univ.erase xstar, α x ^ 2 / s x)
    (h8 : ∀ x y, x ≠ xstar → y ≠ xstar →
      (μ x - μ xstar) ^ 2 / (s xstar / α xstar + s x / α x) =
      (μ y - μ xstar) ^ 2 / (s xstar / α xstar + s y / α y))
    (β : Fin M → ℝ) (hβ : ∀ x, 0 < β x) (hβ1 : ∑ x, β x = 1) (x : Fin M) (hx : x ≠ xstar) :
    ∃ y, y ≠ xstar ∧
      (μ y - μ xstar) ^ 2 / (2 * (s xstar / β xstar + s y / β y)) ≤
      (μ x - μ xstar) ^ 2 / (2 * (s xstar / α xstar + s x / α x)) := by sorry

end BOLDSelect.Balance
