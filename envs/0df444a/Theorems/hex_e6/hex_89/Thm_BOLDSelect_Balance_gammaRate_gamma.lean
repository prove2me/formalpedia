-- Prove2me | Theorems.hex_e6.hex_89.Thm_BOLDSelect_Balance_gammaRate_gamma
-- name    : BOLDSelect.Balance.gammaRate_gamma
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T04:42:38.887437+00:00
-- url     : https://prove2.me/theorems/e689bf76-efcd-5dd5-8be2-62858acd8438
-- title:
--   Closed form of the root of (10) and of $\Gamma_{x,y}$ for gamma distributions
-- statement:
--   Explicit form of the solution of (10) and of the rescaled rate $\Gamma^n_{x,y}$ of (11) for gamma sampling distributions with known shapes.
--
--   Fix shapes $k_z>0$, and for $\theta>0$ let $F_z(\theta)$ be the gamma law with shape $k_z$ and mean $\theta$. Then $I_z(u;\theta)=k_z\big(\frac u\theta-1-\log\frac u\theta\big)$ for $u>0$. Let $x,y$ be alternatives with plug-in means $\theta_x,\theta_y>0$ and sample sizes $N_x,N_y$, not both zero. Then the solution of (10) is the weighted harmonic mean
--
--   $$
--   u=\frac{N_xk_x+N_yk_y}{N_xk_x/\theta_x+N_yk_y/\theta_y},
--   $$
--
--   and
--
--   $$
--   \Gamma_{x,y}=N_xk_x\log\frac{\theta_x}{u}+N_yk_y\log\frac{\theta_y}{u}.
--   $$
--
--   The source notes that for a family other than the normal "one should derive $I_x$ in that setting and obtain an explicit form for (12)–(13); this form will be different from (14)–(15), but will likewise be straightforward to compute" (p. 3372). This theorem gives that explicit form for gamma (in particular exponential, $k_z=1$) families. The BOLD sampling rule (13) compares these closed-form quantities.
--
--   **Formalization Note** The family is `Fam x θ = if 0 < θ then gammaMeasure (k x) (k x / θ) else dirac θ`; $\Gamma$ is `gammaRate`, valued in $[0,\infty]$.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §3, equations (10)-(11) and the remark on explicit forms of (12)-(13) for other families, p. 3372.

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem gammaRate_gamma {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (k : Fin M → ℝ)
    (hk : ∀ x, 0 < k x)
    (hFam : ∀ x θ, Fam x θ = if 0 < θ then gammaMeasure (k x) (k x / θ) else Measure.dirac θ)
    (N : Fin M → ℕ) (θ : Fin M → ℝ) (x y : Fin M) (hθx : 0 < θ x) (hθy : 0 < θ y)
    (hN : 0 < N x + N y) (u : ℝ)
    (hu : u = ((N x : ℝ) * k x + (N y : ℝ) * k y) /
      ((N x : ℝ) * k x / θ x + (N y : ℝ) * k y / θ y)) :
    gammaRate Fam N θ x y = ENNReal.ofReal
      ((N x : ℝ) * k x * Real.log (θ x / u) + (N y : ℝ) * k y * Real.log (θ y / u)) := by sorry

end BOLDSelect.Balance
