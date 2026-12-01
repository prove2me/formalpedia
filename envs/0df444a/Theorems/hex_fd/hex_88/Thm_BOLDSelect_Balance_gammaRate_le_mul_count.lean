-- Prove2me | Theorems.hex_fd.hex_88.Thm_BOLDSelect_Balance_gammaRate_le_mul_count
-- name    : BOLDSelect.Balance.gammaRate_le_mul_count
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T23:35:06.653688+00:00
-- url     : https://prove2.me/theorems/fd88ed95-88fb-553b-a3a2-1956e2e8aca3
-- title:
--   $\Gamma_{x,y}\le C\,N_y$
-- statement:
--   Work under the parameter-space convention of the paper and Assumption 2. Let $x,y$ be alternatives whose true means lie in the interiors of $H_x,H_y$, and let $(N^n,\theta^n)$ be a sequence of states with $\theta^n_z\in\Theta_z$ for all $n,z$, and with $\theta^n_x\to\mu_x$ and $\theta^n_y\to\mu_y$. Then there is a constant $C\ge0$ such that, for all large $n$,
--
--   $$\Gamma^n_{x,y}\le C\,N^n_y .$$
--
--   It follows by evaluating the minimisation characterising $\Gamma$ at $v=\theta^n_x$, and using that $I_y(\theta^n_x;\theta^n_y)\to I_y(\mu_x;\mu_y)<\infty$ (continuity in Assumption 2). It is the upper half of the comparison $\Gamma^n_{x,y}\asymp\min\{N^n_x,N^n_y\}$ used for Theorem 2.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §3 p. 3372 eq. (11); §4 p. 3374, Theorem 2

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace BOLDSelect.Balance

theorem gammaRate_le_mul_count {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ)) (μ : Fin M → ℝ)
    (Θ : Fin M → Set ℝ) (a b : Fin M → ℝ) (hΘ : ParameterSpace Fam μ Θ a b)
    (hA2 : Assumption2 Fam a b)
    (N : ℕ → Fin M → ℕ) (θ : ℕ → Fin M → ℝ) (x y : Fin M)
    (hμx : μ x ∈ Ioo (a x) (b x)) (hμy : μ y ∈ Ioo (a y) (b y))
    (hθΘ : ∀ n z, θ n z ∈ Θ z)
    (hθx : Tendsto (fun n => θ n x) atTop (𝓝 (μ x)))
    (hθy : Tendsto (fun n => θ n y) atTop (𝓝 (μ y))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      gammaRate Fam (N n) (θ n) x y ≤ (N n y : ℝ≥0∞) * ENNReal.ofReal C := by sorry

end BOLDSelect.Balance
