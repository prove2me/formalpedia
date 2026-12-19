-- Prove2me | Theorems.hex_e0.hex_fa.Thm_PriorAgnosticAgg_RegCI_known01_fAlpha_all_alpha_ge
-- name    : PriorAgnosticAgg.RegCI_known01_fAlpha_all_alpha_ge
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:35:54.34629+00:00
-- url     : https://prove2.me/theorems/e0fa4774-440a-5133-8c4a-d0110a65d497
-- title:
--   $\inf_{\alpha\in\mathbb R}R_{\{0,1\}}(f_\alpha)\ge0.02259$
-- statement:
--   **No log-odds aggregator, for any real parameter, beats $0.02259$ on the known state space $\{0,1\}$.** Let $f_\alpha$ be the log-odds aggregation function of Definition 3.1, $\operatorname{logit} f_\alpha(x_1,x_2)=\alpha(\operatorname{logit}x_1+\operatorname{logit}x_2)$, for arbitrary $\alpha\in\mathbb R$. Let $R_{\{0,1\}}(f)$ denote the worst-case expected squared regret of $f$ over all priors and all conditionally independent information structures on the known state space $\Theta=\{0,1\}$ (the benchmark of Proposition 3.5 and Figure 2). Then
--   $$\inf_{\alpha\in\mathbb R}R_{\{0,1\}}(f_\alpha)\ \ge\ \frac{2259}{100000}=0.02259 .$$
--
--   Figure 2 and Proposition 3.5 only consider $\alpha\in[0,1]$. This result shows that leaving that range does not help, so $\alpha=0.5168$ (regret at most $0.022599$) is optimal over the whole real line up to $9\cdot10^{-6}$. Since $0.02259>\tfrac{5\sqrt5-11}{8}\approx0.022542$, no member of the family attains the universal lower bound of Arieli et al. (2018) in this setting.
--
--   **Formalization Note** `Reg f C` is the platform's worst-case regret over instances in the class `C`, valued in `EReal`; `fAlpha α` is defined for every real `α`.
-- source:
--   arXiv:2604.24517v2, Definition 3.1, Proposition 3.5 and Figure 2 (known state space {0,1}); Arieli et al. (2018) bound (5√5−11)/8 quoted in Section 1

import Mathlib
import Definitions.hex_72.hex_9e.Def_PriorAgnosticAgg_fAlpha
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem RegCI_known01_fAlpha_all_alpha_ge :
    (((2259/100000 : ℝ)) : EReal) ≤
      ⨅ α : ℝ, Reg.{u} (fAlpha α) (fun I => I.IsCI ∧ I.θ₁ = 0 ∧ I.θ₂ = 1) := by sorry
end PriorAgnosticAgg
