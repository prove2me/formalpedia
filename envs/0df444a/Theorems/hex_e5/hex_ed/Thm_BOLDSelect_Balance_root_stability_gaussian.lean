-- Prove2me | Theorems.hex_e5.hex_ed.Thm_BOLDSelect_Balance_root_stability_gaussian
-- name    : BOLDSelect.Balance.root_stability_gaussian
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T03:44:43.415783+00:00
-- url     : https://prove2.me/theorems/e5edd71e-d0f9-5d96-b5f9-84ea9963e47a
-- title:
--   Normal case: stability of the solution of (10) under small changes of counts and means
-- statement:
--   For normal sampling distributions, the solution $u_{x,y}$ of equation (10) moves only slightly when the sample sizes grow by a few samples and the sample means change slightly.
--
--   Let every alternative $x$ have the normal family $F_x(\theta)=\mathcal N(\theta,\lambda_x^2)$ with $\lambda_x^2>0$. Let $N\le N'$ be two vectors of sample counts, compared componentwise at $x$ and $y$, with $N_x,N_y\ge1$, and let $\theta,\theta'$ be two vectors of sample means. Then
--
--   $$
--   \big|u_{x,y}(N',\theta')-u_{x,y}(N,\theta)\big|\le\max\big(|\theta'_x-\theta_x|,|\theta'_y-\theta_y|\big)+\frac{(N'_x-N_x)/\lambda_x^2+(N'_y-N_y)/\lambda_y^2}{N_x/\lambda_x^2+N_y/\lambda_y^2}\,|\theta_x-\theta_y| .
--   $$
--
--   Here $u_{x,y}(N,\theta)$ is the precision-weighted average of $\theta_x$ and $\theta_y$ with weights $N_x/\lambda_x^2$ and $N_y/\lambda_y^2$, which follows from the normal rate function $I_x(u;\theta)=(u-\theta)^2/(2\lambda_x^2)$ (p. 3371) and equation (10).
--
--   In the proof sketch of Theorem 3 (p. 3375), the source shows that if $m=O(\sqrt{n\log\log n})$ samples are taken between times $n$ and $n+m$, then $|u^n_{x^*,x}-u^{n+m}_{x^*,x}|=O\big(\sqrt{\log\log n/n}\big)$. This theorem is the deterministic estimate behind that step in the normal case. The first term is $O(\sqrt{\log\log n/n})$ by the law of the iterated logarithm. In the second term the numerator is at most $m$ times a constant, while the denominator is of order $n$, so the term is $O(\sqrt{\log\log n/n})$.
--
--   **Formalization Note** The family is `Fam x θ = gaussianReal θ (s x)` with nonzero variances `s x`; `root Fam N θ x y` is the platform's solution of (10).
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §4, proof sketch of Theorem 3, p. 3375 (|u^n_{x*,x} - u^{n+m}_{x*,x}| = O(sqrt(loglog n / n)) for m = O(sqrt(n loglog n))); normal form of u_{x,y}, p. 3372.

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem root_stability_gaussian {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (s : Fin M → ℝ≥0)
    (hs : ∀ x, s x ≠ 0) (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x))
    (N N' : Fin M → ℕ) (θ θ' : Fin M → ℝ) (x y : Fin M) (hx : 0 < N x) (hy : 0 < N y)
    (hNx : N x ≤ N' x) (hNy : N y ≤ N' y) :
    |root Fam N' θ' x y - root Fam N θ x y| ≤ max |θ' x - θ x| |θ' y - θ y| +
      (((N' x : ℝ) - N x) / s x + ((N' y : ℝ) - N y) / s y) /
        ((N x : ℝ) / s x + (N y : ℝ) / s y) * |θ x - θ y| := by sorry

end BOLDSelect.Balance
