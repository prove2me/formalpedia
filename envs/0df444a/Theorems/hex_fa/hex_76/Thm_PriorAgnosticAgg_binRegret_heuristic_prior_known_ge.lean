-- Prove2me | Theorems.hex_fa.hex_76.Thm_PriorAgnosticAgg_binRegret_heuristic_prior_known_ge
-- name    : PriorAgnosticAgg.binRegret_heuristic_prior_known_ge
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T09:51:53.865077+00:00
-- url     : https://prove2.me/theorems/fa76d0a3-c448-58e9-abc3-008b16f2216d
-- title:
--   Heuristic Prior (SOTA) has regret above $0.02498$ with known states (Table 4)
-- statement:
--   The state-of-the-art Heuristic Prior scheme of Arieli et al. (2018) outputs $g(\hat p(x_1,x_2),x_1,x_2)$, where
--   $$g(\mu,x_1,x_2)=\frac{x_1x_2(1-\mu)}{x_1x_2(1-\mu)+(1-x_1)(1-x_2)\mu},\qquad \hat p(x_1,x_2)=0.49(x_1+x_2)+0.02\cdot\mathbb 1[x_1+x_2>1].$$
--
--   Take the known binary state space $\{0,1\}$ with prior $\Pr[\theta=1]=\tfrac{443}{500}$. The experts have conditionally independent binary signals:
--   1. expert 1 has $\Pr[s_1=1\mid 0]=0$ and $\Pr[s_1=1\mid 1]=\tfrac{239}{250}$, so $s_1=1$ reveals $\theta=1$;
--   2. expert 2's signal is uninformative ($\Pr[s_2=1\mid\theta]=1$), so expert 2 always reports the prior mean.
--
--   On this structure the regret satisfies
--   $$L(f\mid\{0,1\},\pi)\ \ge\ 0.02498 .$$
--   Thus, even in the known-state setting, this scheme does not achieve regret strictly below about $0.0250$, the value in Table 4. This is above the bound $0.022599$ achieved by $f_{0.5168}$ (Proposition 3.5).
-- source:
--   arXiv:2604.24517v2, Table 4 and the paragraph 'Compare to other aggregation schemes', p. 16 (state-of-the-art scheme of Arieli et al. (2018): worst-case regret 0.0250; none of their schemes achieve regret strictly lower than 0.0250); footnote 4, p. 13

import Mathlib
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret

namespace PriorAgnosticAgg
theorem binRegret_heuristic_prior_known_ge :
    (2498 : ℝ) / 100000 ≤ binRegret (fun x₁ x₂ =>
        let μ : ℝ := 0.49 * (x₁ + x₂) + 0.02 * (if 1 < x₁ + x₂ then 1 else 0)
        x₁ * x₂ * (1 - μ) / (x₁ * x₂ * (1 - μ) + (1 - x₁) * (1 - x₂) * μ))
      0 1 (443/500) 0 (239/250) 1 1 := by sorry
end PriorAgnosticAgg
