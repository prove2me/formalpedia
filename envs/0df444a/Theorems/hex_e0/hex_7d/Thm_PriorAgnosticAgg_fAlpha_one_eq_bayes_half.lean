-- Prove2me | Theorems.hex_e0.hex_7d.Thm_PriorAgnosticAgg_fAlpha_one_eq_bayes_half
-- name    : PriorAgnosticAgg.fAlpha_one_eq_bayes_half
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T13:34:42.635559+00:00
-- url     : https://prove2.me/theorems/e07daae2-2d05-51b7-bc62-549385d2c416
-- title:
--   $f_1(x_1,x_2)=\frac{x_1x_2}{x_1x_2+(1-x_1)(1-x_2)}=g(\tfrac12,x_1,x_2)$
-- statement:
--   Section 3.1 explains that the log-odds aggregator $f_\alpha$ implements Bayesian pooling in log-odds on the canonical scale $\theta_1\leftarrow0$, $\theta_2\leftarrow1$, with $\alpha$ tempering the strength of aggregation. At $\alpha=1$ this is literal. For all reports $x_1,x_2\in(0,1)$,
--   $$f_1(x_1,x_2)=\frac{x_1x_2}{x_1x_2+(1-x_1)(1-x_2)}=\frac{x_1x_2(1-\tfrac12)}{x_1x_2(1-\tfrac12)+(1-x_1)(1-x_2)\tfrac12}=g\big(\tfrac12,x_1,x_2\big),$$
--   where $g(\mu,x_1,x_2)$ is the known-$\{0,1\}$ conditionally independent Bayesian forecast with prior mean $\mu$.
--
--   Thus $f_1$ is Bayes-optimal exactly when $\Theta=\{0,1\}$ and $\mu=\tfrac12$. For other priors it double counts the prior log-odds (footnote 3), which the parameter $\alpha<1$ is meant to correct.
--
--   **Formalization Note** $f_\alpha$ is the mission's `fAlpha`; on the open square its value is $1/(1+((1-x_1)/x_1)^\alpha((1-x_2)/x_2)^\alpha)$.
-- source:
--   arXiv:2604.24517v2, Section 3.1, paragraph after Eqn. (1) ('implements the same linear-in-log-odds principle on the canonical [0,1] scale by taking θ1←0, θ2←1'), p. 9; g(μ,x1,x2) from p. 12

import Mathlib
import Definitions.hex_72.hex_9e.Def_PriorAgnosticAgg_fAlpha

namespace PriorAgnosticAgg
theorem fAlpha_one_eq_bayes_half (x₁ x₂ : ℝ) (h₁ : x₁ ∈ Set.Ioo (0:ℝ) 1) (h₂ : x₂ ∈ Set.Ioo (0:ℝ) 1) :
    fAlpha 1 x₁ x₂ = x₁ * x₂ / (x₁ * x₂ + (1 - x₁) * (1 - x₂)) ∧
    fAlpha 1 x₁ x₂ = x₁ * x₂ * (1 - 1 / 2) / (x₁ * x₂ * (1 - 1 / 2) + (1 - x₁) * (1 - x₂) * (1 / 2)) := by sorry
end PriorAgnosticAgg
