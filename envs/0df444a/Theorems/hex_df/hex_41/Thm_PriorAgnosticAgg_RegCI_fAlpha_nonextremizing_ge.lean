-- Prove2me | Theorems.hex_df.hex_41.Thm_PriorAgnosticAgg_RegCI_fAlpha_nonextremizing_ge
-- name    : PriorAgnosticAgg.RegCI_fAlpha_nonextremizing_ge
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:24:21.357019+00:00
-- url     : https://prove2.me/theorems/df412da0-4ded-5c1c-ad93-5ca07238e1fa
-- title:
--   Non-extremizing log-odds aggregators: $\inf_{\alpha\le1/2}R_{\mathrm{CI}}(f_\alpha)\ge0.0295$
-- statement:
--   **Extremizing is necessary in the unknown-state setting.** Let $f_\alpha$ be the log-odds aggregation function of Definition 3.1, $\operatorname{logit} f_\alpha(x_1,x_2)=\alpha(\operatorname{logit}x_1+\operatorname{logit}x_2)$. For $\alpha\le\tfrac12$ the aggregator does not extremize: at $\alpha=\tfrac12$ it is unanimity-preserving ($f_{1/2}(x,x)=x$, averaging in log-odds space), and smaller $\alpha$ shrinks even more towards $\tfrac12$. Let $R_{\mathrm{CI}}(f)$ be the worst-case expected squared regret over all priors, all state spaces $\Theta=\{\theta_1,\theta_2\}\subseteq[0,1]$ and all conditionally independent information structures (Section 2). Then
--   $$\inf_{\alpha\le 1/2}R_{\mathrm{CI}}(f_\alpha)\ \ge\ \frac{295}{10000}=0.0295 .$$
--
--   Theorem 3.2's aggregator $f_{0.585}$ extremizes ($\alpha>\tfrac12$) and has $R_{\mathrm{CI}}\le0.025512$. By this theorem, every non-extremizing member of the family is worse by at least $3.9\cdot10^{-3}$. So the extremization in Definition 3.1, pushing the aggregate beyond the experts' common opinion, is essential to its performance, matching the shape of Figure 1.
--
--   **Formalization Note** `RegCI f` is the platform's worst-case regret over conditionally independent instances, valued in `EReal`.
-- source:
--   arXiv:2604.24517v2, Definition 3.1, Theorem 3.2 and Figure 1 (α = 0.5 is log-odds averaging)

import Mathlib
import Definitions.hex_72.hex_9e.Def_PriorAgnosticAgg_fAlpha
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem RegCI_fAlpha_nonextremizing_ge :
    (((295/10000 : ℝ)) : EReal) ≤ ⨅ α ∈ Set.Iic (1/2:ℝ), RegCI.{u} (fAlpha α) := by sorry
end PriorAgnosticAgg
