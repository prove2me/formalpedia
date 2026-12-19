-- Prove2me | Theorems.hex_ef.hex_60.Thm_PriorAgnosticAgg_RegGen_ge_diag
-- name    : PriorAgnosticAgg.RegGen_ge_diag
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T03:26:07.457199+00:00
-- url     : https://prove2.me/theorems/ef6067d3-8237-5170-942a-72f76b881013
-- title:
--   XOR lower bound: $R_{\mathrm{Gen}}(f)\ge(f(x,x)-x)^2+x(1-x)$
-- statement:
--   **The XOR lower bound for any aggregator.** Fix $x\in(0,1)$ and consider the following information structure on the state space $\Theta=\{0,1\}$. The prior is $\Pr[\theta=1]=x$. Expert 1 observes a fair coin $s_1\in\{0,1\}$ independent of $\theta$, and expert 2 observes $s_2=s_1$ if $\theta=1$ and $s_2=1-s_1$ if $\theta=0$. Each signal alone is independent of $\theta$, so both experts report $x$. The pair $(s_1,s_2)$ reveals $\theta$, so the omniscient forecast is $\theta$ itself. Consequently every aggregation function $f$ satisfies
--   $$R^{\{0,1\}}(f)\ \ge\ \bigl(f(x,x)-x\bigr)^2+x(1-x)\qquad\text{and}\qquad R_{\mathrm{Gen}}(f)\ \ge\ \bigl(f(x,x)-x\bigr)^2+x(1-x).$$
--   Here $R^{\{0,1\}}(f)$ is the worst-case expected squared regret of $f$ against the omniscient Bayesian forecast over all information structures on $\Theta=\{0,1\}$, and $R_{\mathrm{Gen}}(f)$ is the same over all state spaces $\{\theta_1\le\theta_2\}\subseteq[0,1]$.
--
--   Taking $x=\tfrac12$ gives $R_{\mathrm{Gen}}(f)\ge\tfrac14+\bigl(f(\tfrac12,\tfrac12)-\tfrac12\bigr)^2\ge\tfrac14$, the lower bound of Corollary 4.2 (inherited there from Arieli et al., 2018). In general the bound shows that an aggregator can attain the general minimax value $\tfrac14$ only if its diagonal $g(x)=f(x,x)$ satisfies $|g(x)-x|\le|x-\tfrac12|$ for all $x$, that is, only if $g(x)$ lies between $\tfrac12$ and $2x-\tfrac12$.
--
--   **Formalization Note** The structure is realized with signal spaces `ULift Bool`. `Reg f (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1)` and `RegGen f` are suprema valued in `EReal`; no measurability or range assumption on `f` is needed.
-- source:
--   arXiv:2604.24517v2, Corollary 4.2 (general information structures, lower bound 1/4 inherited from Arieli et al. 2018); Lemma 2.1

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem RegGen_ge_diag (f : ℝ → ℝ → ℝ) (x : ℝ) (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    (((f x x - x) ^ 2 + x * (1 - x) : ℝ) : EReal) ≤ Reg.{u} f (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) ∧
    (((f x x - x) ^ 2 + x * (1 - x) : ℝ) : EReal) ≤ RegGen.{u} f := by sorry
end PriorAgnosticAgg
