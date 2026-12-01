-- Prove2me | Theorems.hex_e8.hex_10.Thm_BOLDSelect_Balance_bold_suboptimal_sampled_in_windows
-- name    : BOLDSelect.Balance.bold_suboptimal_sampled_in_windows
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T01:20:45.358954+00:00
-- url     : https://prove2.me/theorems/e810f0b7-d9eb-5061-bc88-39f62c6b0139
-- title:
--   Some suboptimal alternative is sampled in every window $[(1-\varepsilon)n,n]$ (strictly convex rates)
-- statement:
--   This is the pathwise $o(n)$ form of the "similar, symmetric argument" in the paper's proof of Theorem 3: the number of consecutive stages at which only the best alternative $x^*$ is sampled is small compared with $n$.
--
--   Consider one sample path of BOLD with $M>2$ alternatives, true means $\mu_x$ (distinct, best alternative $x^*$, each $\mu_x$ interior to $H_x$), a parameter space $\Theta$, and Assumptions 1-3. Assume:
--
--   1. along the path, the running averages of the observations of each alternative converge to its mean (law of large numbers);
--   2. every alternative is sampled infinitely often (consistency);
--   3. for each $z$ and $q\in\Theta_z$, $u\mapsto D_z(u;q)$ is strictly increasing on the effective domain (strict convexity of the rate functions).
--
--   Then for every $\varepsilon>0$, for all sufficiently large $n$ some suboptimal alternative is sampled at a stage of the window $[(1-\varepsilon)n,\,n]$:
--   $$
--   \exists\,t\in[(1-\varepsilon)n,\,n]:\qquad x^t\neq x^* .
--   $$
--
--   Together with the companion result for $x^*$, this shows that, along consistent paths, the level crossings of $\Delta^n$ happen in windows that are short relative to $n$. During a long stretch in which only $x^*$ is sampled, every suboptimal share $N_y/(N_{x^*}+N_y)$ drops by a definite amount. Every balance term then decreases, one of them by a definite amount, which contradicts $\Delta^n\to1$.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §4, discussion of the proof of Theorem 3, p. 3374 ('a similar, symmetric argument can be made for the case where x^n != x* and Delta^n crosses the level 1 from below'). Pathwise o(n) version; strict convexity is an added hypothesis.

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace BOLDSelect.Balance

theorem bold_suboptimal_sampled_in_windows
    {M : ℕ} (hM : 2 < M)
    (Fam : Fin M → ℝ → Measure ℝ) (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ))
    (μ : Fin M → ℝ) (hμ : Function.Injective μ)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (a b : Fin M → ℝ) (hH : ∀ x, a x < b x ∧ μ x ∈ Set.Ioo (a x) (b x))
    (Θ : Fin M → Set ℝ) (hΘ : ParameterSpace Fam μ Θ a b)
    (hA1 : Assumption1 Fam a b) (hA2 : Assumption2 Fam a b) (hA3 : Assumption3 Fam)
    (hS : ∀ z, ∀ q ∈ Θ z, ∀ u v, (u, q) ∈ effDom Fam z → (v, q) ∈ effDom Fam z → u < v →
      rateD Fam z u q < rateD Fam z v q)
    (w : Fin M → ℕ → ℝ) (hwΘ : ∀ x k, w x k ∈ Θ x)
    (hLLN : ∀ x, Tendsto (fun k : ℕ => (∑ j ∈ Finset.range k, w x j) / (k : ℝ)) atTop
      (𝓝 (μ x)))
    (θ0 : Fin M → ℝ) (hθ0 : ∀ x, θ0 x ∈ Θ x) (xs : ℕ → Fin M)
    (hxs : IsBOLD Fam θ0 w xs)
    (hcons : ∀ x : Fin M, Tendsto (fun n => sampleCount xs n x) atTop atTop) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∃ t : ℕ, (1 - ε) * (n : ℝ) ≤ t ∧ t ≤ n ∧ xs t ≠ xstar := by sorry

end BOLDSelect.Balance
