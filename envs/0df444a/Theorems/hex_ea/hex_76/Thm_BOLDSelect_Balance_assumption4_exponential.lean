-- Prove2me | Theorems.hex_ea.hex_76.Thm_BOLDSelect_Balance_assumption4_exponential
-- name    : BOLDSelect.Balance.assumption4_exponential
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T04:02:56.013402+00:00
-- url     : https://prove2.me/theorems/ea766a69-d714-5b4b-837d-078a89316d46
-- title:
--   Assumption 4 holds for exponential distributions
-- statement:
--   Assumption 4 holds for exponential sampling distributions.
--
--   Let every alternative have the exponential family parametrised by its mean: for $\theta>0$ the member is the exponential distribution with mean $\theta$. For $\theta\le0$, outside the parameter space, the member is the point mass at $\theta$. On the effective domain $(0,\infty)^2$, the rate function is $I_x(u;\theta)=\frac u\theta-1-\log\frac u\theta$, and $D_x(u;\theta)=\frac1\theta-\frac1u$. Their $\theta$-derivatives are
--
--   $$
--   \frac{\partial I_x}{\partial\theta}(u;\theta)=-\frac{u}{\theta^2}+\frac1\theta,\qquad
--   \frac{\partial D_x}{\partial\theta}(u;\theta)=-\frac1{\theta^2},
--   $$
--
--   and both are continuously differentiable in $(u,\theta)$ on the effective domain.
--
--   The source states that its four assumptions "can be shown to hold on a variety of useful output distributions" (p. 3373). Together with the platform theorem `assumptions_exponential`, which covers the parameter-space convention, Assumptions 1–3 and positive curvature, this shows that the exponential family satisfies all four assumptions of the source.
--
--   **Formalization Note** The family is `Fam x θ = if 0 < θ then expMeasure θ⁻¹ else dirac θ`; the derivatives are Lean `deriv`s of `(rateI Fam x u ·).toReal` and of `rateD Fam x u ·`.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §4, Assumption 4, p. 3374 ("all four can be shown to hold on a variety of useful output distributions", p. 3373).

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem assumption4_exponential {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = if 0 < θ then expMeasure θ⁻¹ else Measure.dirac θ) :
    Assumption4 Fam := by sorry

end BOLDSelect.Balance
