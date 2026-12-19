-- Prove2me | Theorems.hex_de.hex_1e.Thm_PriorAgnosticAgg_binRegret_kong_known_ge
-- name    : PriorAgnosticAgg.binRegret_kong_known_ge
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:05:33.329148+00:00
-- url     : https://prove2.me/theorems/de1ebf76-77be-512f-ad58-d0d7034492ca
-- title:
--   Known $\{0,1\}$: one instance gives every Kong et al. aggregator ($\hat\lambda\le1$) regret at least $0.02599$
-- statement:
--   **A known-state instance on which every Kong et al. aggregator with $\hat\lambda\le1$ does no better than $\hat\lambda=1$.** For a parameter $\hat\lambda$, Kong et al. (2024) aggregate reports $x_1,x_2$ by Eqn. (7) of the source,
--   $$f^{\hat\lambda}_{\mathrm{ap}}(x_1,x_2)=\frac{(1-\hat\mu)^{2\hat\lambda-1}x_1x_2}{(1-\hat\mu)^{2\hat\lambda-1}x_1x_2+\hat\mu^{2\hat\lambda-1}(1-x_1)(1-x_2)},\qquad\hat\mu=\frac{x_1+x_2}{2}.$$
--   Consider the known state space $\Theta=\{0,1\}$ with prior $\Pr[\theta=1]=\tfrac{22}{25}$. Expert 1's signal is high with probability $0$ in state $0$ and $\tfrac{953}{1000}$ in state $1$, and expert 2 is uninformative. Then for every $\hat\lambda\le1$,
--   $$\mathrm{binRegret}\bigl(f^{\hat\lambda}_{\mathrm{ap}};\ 0,1,\tfrac{22}{25},0,\tfrac{953}{1000},1,1\bigr)\ \ge\ \frac{2599}{100000}=0.02599 .$$
--
--   On this instance a high signal reveals $\theta=1$ and costs nothing. After a low signal expert 1 reports $\tfrac{517}{2017}$, expert 2 reports the prior $\tfrac{22}{25}$, and the omniscient forecast equals expert 1's report. The aggregate after a low signal decreases as $\hat\lambda$ increases, and it overshoots the omniscient forecast for every $\hat\lambda\le1$. So the regret is smallest at $\hat\lambda=1$, where Kong et al.'s rule coincides with the Average Prior scheme of Arieli et al. (2018) and the regret is $\approx0.025991$.
--
--   **Formalization Note** The aggregator is written inline with exponent `2 * l - 1`; $u_2=v_2=1$ makes expert 2's signal constant.
-- source:
--   arXiv:2604.24517v2, Eqn. (7) (Kong et al. 2024 aggregator), Section 3.2 paragraph "Compare to other aggregation schemes" and Table 4 (known state space {0,1})

import Mathlib
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret

namespace PriorAgnosticAgg
theorem binRegret_kong_known_ge (l : ℝ) (hl : l ≤ 1) :
    (2599/100000 : ℝ) ≤ binRegret (fun x₁ x₂ =>
        (1 - (x₁ + x₂) / 2) ^ (2 * l - 1) * x₁ * x₂ /
        ((1 - (x₁ + x₂) / 2) ^ (2 * l - 1) * x₁ * x₂ +
          ((x₁ + x₂) / 2) ^ (2 * l - 1) * (1 - x₁) * (1 - x₂)))
      0 1 (22/25) 0 (953/1000) 1 1 := by sorry
end PriorAgnosticAgg
