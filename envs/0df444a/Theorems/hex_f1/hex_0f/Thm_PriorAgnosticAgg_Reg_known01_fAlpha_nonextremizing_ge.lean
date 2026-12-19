-- Prove2me | Theorems.hex_f1.hex_0f.Thm_PriorAgnosticAgg_Reg_known01_fAlpha_nonextremizing_ge
-- name    : PriorAgnosticAgg.Reg_known01_fAlpha_nonextremizing_ge
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:26:01.136051+00:00
-- url     : https://prove2.me/theorems/f10fbd69-8a67-54b6-93ab-af538abd3427
-- title:
--   Known $\{0,1\}$, non-extremizing: $\inf_{\alpha\le1/2}R_{\{0,1\}}(f_\alpha)\ge0.02289$
-- statement:
--   **Extremizing is necessary on the known state space $\{0,1\}$ too.** Let $f_\alpha$ be the log-odds aggregation function of Definition 3.1, $\operatorname{logit} f_\alpha(x_1,x_2)=\alpha(\operatorname{logit}x_1+\operatorname{logit}x_2)$. For $\alpha\le\tfrac12$ it does not extremize: $\alpha=\tfrac12$ is averaging in log-odds space, and smaller $\alpha$ shrinks further towards $\tfrac12$. Let $R_{\{0,1\}}(f)$ be the worst-case expected squared regret over all priors and all conditionally independent information structures on the known state space $\Theta=\{0,1\}$ (the benchmark of Proposition 3.5 and Figure 2). Then
--   $$\inf_{\alpha\le1/2}R_{\{0,1\}}(f_\alpha)\ \ge\ \frac{2289}{100000}=0.02289 .$$
--
--   Proposition 3.5 shows that the mildly extremizing $f_{0.5168}$ achieves $R_{\{0,1\}}\le0.022599$. By this theorem, every non-extremizing member of the family is worse by at least $2.9\cdot10^{-4}$, and stays at least $3.4\cdot10^{-4}$ above the Arieli et al. lower bound $\frac{5\sqrt5-11}{8}\approx0.022542$. This is consistent with Figure 2, where regret drops sharply as $\alpha$ moves past $\tfrac12$ towards $0.517$.
--
--   **Formalization Note** `Reg f C` is the platform's worst-case regret over instances in the class `C`, valued in `EReal`.
-- source:
--   arXiv:2604.24517v2, Definition 3.1, Proposition 3.5 and Figure 2 (known state space {0,1})

import Mathlib
import Definitions.hex_72.hex_9e.Def_PriorAgnosticAgg_fAlpha
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem Reg_known01_fAlpha_nonextremizing_ge :
    (((2289/100000 : ℝ)) : EReal) ≤
      ⨅ α ∈ Set.Iic (1/2:ℝ), Reg.{u} (fAlpha α) (fun I => I.IsCI ∧ I.θ₁ = 0 ∧ I.θ₂ = 1) := by sorry
end PriorAgnosticAgg
