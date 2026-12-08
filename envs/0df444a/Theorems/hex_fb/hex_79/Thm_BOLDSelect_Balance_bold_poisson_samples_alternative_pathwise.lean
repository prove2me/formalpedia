-- Prove2me | Theorems.hex_fb.hex_79.Thm_BOLDSelect_Balance_bold_poisson_samples_alternative_pathwise
-- name    : BOLDSelect.Balance.bold_poisson_samples_alternative_pathwise
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T20:33:36.130104+00:00
-- url     : https://prove2.me/theorems/fb793ad4-8a84-501c-9c34-7d27c1f41684
-- title:
--   Poisson BOLD (pathwise): an alternative whose competitors start positive is eventually sampled
-- statement:
--   Pathwise, a Poisson BOLD run cannot ignore an alternative forever: under positive initial means and a law of large numbers with distinct limits, every alternative $z$ whose competitors all have a positive first observation is sampled at some finite stage.
--
--   Consider $M$ alternatives with the Poisson family. Fix a deterministic observation array $w_x(k)\ge0$, initial means $\theta^0_x>0$, and an alternative $z$. Assume that:
--
--   1. $w_y(0)>0$ for every $y\ne z$;
--   2. the running averages converge, $\frac1k\sum_{j<k}w_x(j)\to\mu_x$ for every $x$, with pairwise distinct limits $\mu_x$.
--
--   Then for every run $x^0,x^1,\dots$ of BOLD (Figure 1) on $w$,
--
--   $$
--   \exists\, n:\qquad x^n=z .
--   $$
--
--   This is the pathwise core of the consistency argument of Theorem 1 for a single alternative: as long as $z$ has sample size $0$, BOLD only samples inside the current argmax, and condition (12) at the eventual leader fails in the limit. Combined with the boundary freeze of the Poisson family, it shows that the best alternative is eventually sampled and, if its first observation is $0$, then frozen below the others.
--
--   **Formalization Note** The observations of $z$ itself are unconstrained. The Poisson family is $\theta\mapsto\mathrm{Poisson}(\theta)$ pushed forward to $\mathbb R$, with a Dirac mass for $\theta\le0$. `IsBOLD` allows arbitrary tie-breaking.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, BOLD Figure 1, conditions (10)-(13), pp. 3371-3372; Section 4: Theorem 1 and its proof outline, p. 3374; Poisson family

import Theorems.hex_8d.hex_31.Thm_BOLDSelect_Balance_rateI_poisson
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem bold_poisson_samples_alternative_pathwise {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (θ0 : Fin M → ℝ) (hθ0 : ∀ x, 0 < θ0 x) (w : Fin M → ℕ → ℝ) (hw : ∀ x k, 0 ≤ w x k)
    (z : Fin M) (hw0 : ∀ y, y ≠ z → 0 < w y 0) (μ : Fin M → ℝ) (hμ : Function.Injective μ)
    (hLLN : ∀ x, Tendsto (fun k : ℕ => (∑ j ∈ Finset.range k, w x j) / (k : ℝ)) atTop (𝓝 (μ x)))
    (xs : ℕ → Fin M) (hxs : IsBOLD Fam θ0 w xs) : ∃ n, xs n = z := by sorry

end BOLDSelect.Balance
