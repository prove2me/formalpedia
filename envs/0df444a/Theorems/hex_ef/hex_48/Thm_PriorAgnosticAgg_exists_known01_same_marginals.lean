-- Prove2me | Theorems.hex_ef.hex_48.Thm_PriorAgnosticAgg_exists_known01_same_marginals
-- name    : PriorAgnosticAgg.exists_known01_same_marginals
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T14:49:16.124992+00:00
-- url     : https://prove2.me/theorems/ef4855ca-9279-5adf-b544-f13aa4bc25dd
-- title:
--   $\{0,1\}$-state twin with the same marginal forecast laws and the same regret
-- statement:
--   For every instance $(\Theta,\pi)$ with $\Theta=\{\theta_1\le\theta_2\}\subset[0,1]$ and arbitrary measurable signal spaces, there is an instance $(\{0,1\},\pi')$ such that:
--   1. its state space is the known space $\{0,1\}$;
--   2. it is Blackwell-ordered whenever $\pi$ is;
--   3. each expert's marginal forecast distribution is the same under $\pi'$ as under $\pi$: $P_i'=P_i$ for $i=1,2$;
--   4. every Borel measurable aggregation function $f:[0,1]^2\to[0,1]$ has the same regret, $L(f\mid\{0,1\},\pi')=L(f\mid\Theta,\pi)$.
--
--   So outside conditional independence, an aggregator who knows the experts' marginal forecast distributions (Section 5) cannot tell the instance from a known-$\{0,1\}$ instance and faces the same regret on it. One such $\pi'$ keeps the law of the signals and draws $\theta'=1$ with probability $f^{\mathrm{Bayes}}_\pi(s)$.
--
--   This complements Section 5. There, Proposition 5.4 shows that the known-$\{0,1\}$ hard instance of Arieli et al. (2018) keeps the regret at $1/4$ for general structures even with known marginals. Under conditional independence, by contrast, different state spaces with equal marginals are exactly what drives the Theorem 5.1 lower bound.
-- source:
--   arXiv:2604.24517v2, Section 5 (p. 19) and Proposition 5.4 (p. 24); proof of Corollary 4.1 (p. 18)

import Mathlib
import Definitions.hex_c1.hex_6c.Def_PriorAgnosticAgg_MarginalAgg

universe u
open MeasureTheory

namespace PriorAgnosticAgg
theorem exists_known01_same_marginals (I : Instance.{u}) :
    ∃ J : Instance.{u}, J.θ₁ = 0 ∧ J.θ₂ = 1 ∧ (I.IsBlackwellOrdered → J.IsBlackwellOrdered) ∧
      J.reportLaw₁ = I.reportLaw₁ ∧ J.reportLaw₂ = I.reportLaw₂ ∧
      ∀ f : ℝ → ℝ → ℝ, IsAggFn f → Measurable (Function.uncurry f) → regret f J = regret f I := by sorry
end PriorAgnosticAgg
