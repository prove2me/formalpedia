-- Prove2me | Theorems.hex_fb.hex_d6.Thm_PriorAgnosticAgg_RegGen_fAlpha_small_eq
-- name    : PriorAgnosticAgg.RegGen_fAlpha_small_eq
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T03:39:31.177554+00:00
-- url     : https://prove2.me/theorems/fbd63425-602f-5263-a81d-8f584d7e3c33
-- title:
--   $R_{\mathrm{Gen}}(f_\alpha)=1/4$ for all $0\le\alpha\le1/2$
-- statement:
--   **Every log-odds aggregator with $\alpha\le\tfrac12$ is minimax-optimal on general information structures.** Let $f_\alpha$ be the log-odds aggregation function of Definition 3.1,
--   $$\operatorname{logit} f_\alpha(x_1,x_2)=\alpha\bigl(\operatorname{logit}x_1+\operatorname{logit}x_2\bigr),\qquad\text{i.e.}\qquad \frac{1-f_\alpha}{f_\alpha}=\Bigl(\frac{1-x_1}{x_1}\cdot\frac{1-x_2}{x_2}\Bigr)^{\alpha},$$
--   for interior reports, with the boundary convention of the definition. Let $R_{\mathrm{Gen}}(f)$ be the worst-case expected squared regret of $f$ against the omniscient Bayesian forecast $\mathbb E[\theta\mid s_1,s_2]$. The supremum is over all state spaces $\{\theta_1\le\theta_2\}\subseteq[0,1]$, all priors and all information structures, with no independence or ordering assumption (Section 4.2). Then for every real $\alpha$ with $0\le\alpha\le\tfrac12$,
--   $$R_{\mathrm{Gen}}(f_\alpha)=\frac14 .$$
--
--   By Corollary 4.2, $\tfrac14$ is the minimax value over general structures. This covers every $\alpha\in[0,\tfrac12]$, rational or irrational, and contains the earlier cases $\alpha=\tfrac14$ and $\alpha=\tfrac12$. Together with the case $\alpha=\tfrac34$ and the strict inequality $R_{\mathrm{Gen}}(f_\alpha)>\tfrac14$ for every $\alpha>1$, this leaves only $\alpha\in(\tfrac12,1]\setminus\{\tfrac34\}$ formally open; numerically the threshold for general-structure optimality is $\alpha=1$.
--
--   **Formalization Note** `RegGen f` is the platform's worst-case regret over all instances, valued in `EReal`; `fAlpha α` uses real powers of the odds and the platform's boundary convention for reports $0$ and $1$.
-- source:
--   arXiv:2604.24517v2, Definition 3.1 (log-odds aggregation function f_alpha) and Corollary 4.2 (general information structures: inf_f Reg = 1/4), Lemma 2.1 (regret = E[(f - p12)^2])

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Definitions.hex_72.hex_9e.Def_PriorAgnosticAgg_fAlpha
universe u

namespace PriorAgnosticAgg
theorem RegGen_fAlpha_small_eq (α : ℝ) (hα : α ∈ Set.Icc (0:ℝ) (1 / 2)) :
    RegGen.{u} (fAlpha α) = ((1 / 4 : ℝ) : EReal) := by sorry
end PriorAgnosticAgg
