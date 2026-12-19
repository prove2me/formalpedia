-- Prove2me | Theorems.hex_ee.hex_70.Thm_PriorAgnosticAgg_RegCI_fAlpha_all_alpha_ge
-- name    : PriorAgnosticAgg.RegCI_fAlpha_all_alpha_ge
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:32:57.392824+00:00
-- url     : https://prove2.me/theorems/ee700d74-9866-5210-9683-3b4d1aefdff4
-- title:
--   $\inf_{\alpha\in\mathbb R}R_{\mathrm{CI}}(f_\alpha)\ge0.02551$
-- statement:
--   **No log-odds aggregator beats $0.02551$, whatever the parameter.** Let $f_\alpha$ be the log-odds aggregation function of Definition 3.1, $\operatorname{logit} f_\alpha(x_1,x_2)=\alpha(\operatorname{logit}x_1+\operatorname{logit}x_2)$, now for an arbitrary real parameter $\alpha$, and let $R_{\mathrm{CI}}(f)$ be its worst-case expected squared regret over all priors, all state spaces $\Theta=\{\theta_1,\theta_2\}\subseteq[0,1]$, and all conditionally independent information structures (Section 2). Then
--   $$\inf_{\alpha\in\mathbb R}R_{\mathrm{CI}}(f_\alpha)\ \ge\ \frac{2551}{100000}=0.02551 .$$
--
--   The paper's Figure 1 and Theorem 3.2 restrict attention to $\alpha\in[0,1]$ (averaging in log-odds space corresponds to $\alpha=\tfrac12$, summing to $\alpha=1$). This result shows that extrapolating beyond that range ($\alpha>1$: more aggressive than naive Bayes; $\alpha<0$: anti-aggregation) cannot help either. Combined with $R_{\mathrm{CI}}(f_{0.585})\le0.025512$ (Theorem 3.2), the best worst-case regret attainable by any member of the family lies in $[0.02551,\,0.025512]$.
--
--   **Formalization Note** `RegCI f` is the platform's worst-case regret over conditionally independent instances, valued in `EReal`; `fAlpha α` is defined for every real `α`.
-- source:
--   arXiv:2604.24517v2, Definition 3.1, Theorem 3.2 and the worst-case configuration reported in its proof, Figure 1

import Mathlib
import Definitions.hex_72.hex_9e.Def_PriorAgnosticAgg_fAlpha
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem RegCI_fAlpha_all_alpha_ge :
    (((2551/100000 : ℝ)) : EReal) ≤ ⨅ α : ℝ, RegCI.{u} (fAlpha α) := by sorry
end PriorAgnosticAgg
