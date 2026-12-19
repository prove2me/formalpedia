-- Prove2me | Theorems.hex_df.hex_e3.Thm_PriorAgnosticAgg_RegM_fAlphaGamma_prior_consistent_ge
-- name    : PriorAgnosticAgg.RegM_fAlphaGamma_prior_consistent_ge
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:21:58.437489+00:00
-- url     : https://prove2.me/theorems/dfe36439-56d9-5b34-b6db-63b618992a21
-- title:
--   Prior-consistent $f_{\alpha,2\alpha-1}$: $\inf_\alpha R^{\mathrm M}_{\mathrm{CI}}\ge0.0232$
-- statement:
--   **Prior-consistent generalized log-odds aggregators cost at least $0.0232$.** Let $f^{\mu}_{\alpha,\gamma}$ be the generalized log-odds aggregation function of Definition 5.2,
--   $$\operatorname{logit} f^{\mu}_{\alpha,\gamma}(x_1,x_2)=\alpha\bigl(\operatorname{logit}x_1+\operatorname{logit}x_2\bigr)-\gamma\operatorname{logit}\mu ,$$
--   with $\mu$ the prior mean read off from the experts' marginal report distributions. The aggregator is *prior-consistent* if two experts who both report the prior mean are aggregated to the prior mean, $f^{\mu}_{\alpha,\gamma}(\mu,\mu)=\mu$; this holds for every $\mu$ exactly when $2\alpha-\gamma=1$. Let $R^{\mathrm M}_{\mathrm{CI}}$ be the worst-case expected squared regret of a marginal-aware aggregator over all conditionally independent information structures with unknown state space (Section 5). Then
--   $$\inf_{\alpha\in\mathbb R}R^{\mathrm M}_{\mathrm{CI}}\bigl(f_{\alpha,\,2\alpha-1}\bigr)\ \ge\ \frac{232}{10000}=0.0232 .$$
--
--   Proposition 5.3's tuning $(\alpha,\gamma)=(0.656089,0.498268)$ has $2\alpha-\gamma\approx0.814<1$ and worst-case regret $\approx0.022763$. By this theorem, every prior-consistent member of the family is worse by at least $4.4\cdot10^{-4}$. So the optimal generalized log-odds aggregator necessarily violates prior consistency: it shrinks the aggregate of two prior-mean reports towards $\tfrac12$. (Numerically, the best prior-consistent choice is $\alpha\approx0.65$, with worst-case regret about $0.02322$.)
--
--   **Formalization Note** `RegM g C` is the platform's worst-case regret of a marginal-aware aggregator over the class `C`, valued in `EReal`; the aggregator receives expert 1's marginal `P₁` and uses its mean as $\mu$.
-- source:
--   arXiv:2604.24517v2, Definition 5.2 and Proposition 5.3 (known-marginal setting, Section 5.1)

import Mathlib
import Definitions.hex_c1.hex_6c.Def_PriorAgnosticAgg_MarginalAgg
import Definitions.hex_d9.hex_e1.Def_PriorAgnosticAgg_fAlphaGamma
universe u

namespace PriorAgnosticAgg
theorem RegM_fAlphaGamma_prior_consistent_ge :
    (((232/10000 : ℝ)) : EReal) ≤
      ⨅ α : ℝ, RegM.{u} (fun P₁ _ => fAlphaGamma α (2 * α - 1) (∫ x, x ∂P₁)) Instance.IsCI := by sorry
end PriorAgnosticAgg
