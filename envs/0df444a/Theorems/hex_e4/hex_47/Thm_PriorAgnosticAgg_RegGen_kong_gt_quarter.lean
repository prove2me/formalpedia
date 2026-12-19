-- Prove2me | Theorems.hex_e4.hex_47.Thm_PriorAgnosticAgg_RegGen_kong_gt_quarter
-- name    : PriorAgnosticAgg.RegGen_kong_gt_quarter
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T04:54:27.544343+00:00
-- url     : https://prove2.me/theorems/e447288e-940c-5eb6-a15f-e1aa80a8b25b
-- title:
--   Kong et al. aggregator with $\hat\lambda<1/2$: $R_{\mathrm{Gen}}>1/4$
-- statement:
--   **Kong et al.'s aggregator with $\hat\lambda<\tfrac12$ is not minimax on general information structures.** For a real parameter $\hat\lambda$, let $f^{\hat\lambda}_{\mathrm{ap}}$ be the Kong et al. (2024) aggregator of Eqn. (7), with prior proxy $\hat\mu=(x_1+x_2)/2$:
--   $$f^{\hat\lambda}_{\mathrm{ap}}(x_1,x_2)=\frac{(1-\hat\mu)^{2\hat\lambda-1}x_1x_2}{(1-\hat\mu)^{2\hat\lambda-1}x_1x_2+\hat\mu^{2\hat\lambda-1}(1-x_1)(1-x_2)} .$$
--   If $\hat\lambda<\tfrac12$, then
--   $$R_{\{0,1\}}\bigl(f^{\hat\lambda}_{\mathrm{ap}}\bigr)>\frac14\qquad\text{and}\qquad R_{\mathrm{Gen}}\bigl(f^{\hat\lambda}_{\mathrm{ap}}\bigr)>\frac14 .$$
--   Here $R_{\{0,1\}}$ is the worst-case regret over all information structures with state space $\{0,1\}$, and $R_{\mathrm{Gen}}$ is the worst case over all state spaces $\{\theta_1\le\theta_2\}\subseteq[0,1]$, priors and information structures (Section 4.2).
--
--   By Corollary 4.2, the minimax value over general structures is $\tfrac14$. So for $\hat\lambda<\tfrac12$ the aggregator does strictly worse than the trivial forecast $\tfrac12$. On interior reports, $\hat\lambda=\tfrac12$ gives the naive-Bayes rule $f_1$ and $\hat\lambda=1$ gives the Average Prior rule; with the platform's boundary conventions, both attain $\tfrac14$ on general structures. Thus $\hat\lambda=\tfrac12$ is the lower threshold of optimality on general structures, mirroring the threshold $\alpha=1$ for the log-odds family.
--
--   **Formalization Note** The aggregator is written inline as a function of $(x_1,x_2)$, with Lean's real power `Real.rpow`. `Reg f C` is the worst-case regret over instances satisfying `C`, and `RegGen f` the worst case over all instances, both valued in `EReal`.
-- source:
--   arXiv:2604.24517v2, Eqn. (7) (Kong et al. 2024 aggregator with prior proxy (x1+x2)/2, Section 3.3, Table 2), Corollary 4.2 (general information structures: inf_f Reg = 1/4)

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem RegGen_kong_gt_quarter (l : ℝ) (hl : l < 1 / 2) :
    ((1 / 4 : ℝ) : EReal) < Reg.{u} (fun x₁ x₂ : ℝ =>
        (1 - (x₁ + x₂) / 2) ^ (2 * l - 1) * x₁ * x₂ /
        ((1 - (x₁ + x₂) / 2) ^ (2 * l - 1) * x₁ * x₂ +
          ((x₁ + x₂) / 2) ^ (2 * l - 1) * (1 - x₁) * (1 - x₂))) (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) ∧
    ((1 / 4 : ℝ) : EReal) < RegGen.{u} (fun x₁ x₂ : ℝ =>
        (1 - (x₁ + x₂) / 2) ^ (2 * l - 1) * x₁ * x₂ /
        ((1 - (x₁ + x₂) / 2) ^ (2 * l - 1) * x₁ * x₂ +
          ((x₁ + x₂) / 2) ^ (2 * l - 1) * (1 - x₁) * (1 - x₂))) := by sorry
end PriorAgnosticAgg
