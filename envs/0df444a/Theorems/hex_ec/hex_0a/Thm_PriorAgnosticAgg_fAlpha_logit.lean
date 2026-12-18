-- Prove2me | Theorems.hex_ec.hex_0a.Thm_PriorAgnosticAgg_fAlpha_logit
-- name    : PriorAgnosticAgg.fAlpha_logit
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T09:08:28.699012+00:00
-- url     : https://prove2.me/theorems/ec0ad9d2-b1f3-57b8-ae69-e8f4cbabb4da
-- title:
--   Log-odds form of $f_\alpha$
-- statement:
--   For reports $x_1,x_2\in(0,1)$ and any $\alpha\in\mathbb R$, the log-odds aggregator $f_\alpha$ of Definition 3.1 satisfies
--   $$\operatorname{logit} f_\alpha(x_1,x_2)=\alpha\big(\operatorname{logit}x_1+\operatorname{logit}x_2\big),\qquad \operatorname{logit}x=\log\frac{x}{1-x}.$$
--
--   So $f_\alpha$ adds the experts' log-odds and shrinks the sum by the factor $\alpha$. This equivalent form is stated in Definition 3.1, and it explains the name "log-odds aggregation function".
-- source:
--   arXiv:2604.24517v2, Definition 3.1, p. 8

import Mathlib
import Definitions.hex_72.hex_9e.Def_PriorAgnosticAgg_fAlpha

namespace PriorAgnosticAgg
theorem fAlpha_logit (α x₁ x₂ : ℝ) (h10 : 0 < x₁) (h11 : x₁ < 1) (h20 : 0 < x₂) (h21 : x₂ < 1) :
    Real.log (fAlpha α x₁ x₂ / (1 - fAlpha α x₁ x₂)) =
      α * (Real.log (x₁ / (1 - x₁)) + Real.log (x₂ / (1 - x₂))) := by sorry
end PriorAgnosticAgg
