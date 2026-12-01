-- Prove2me | Theorems.hex_dd.hex_3f.Thm_BOLDSelect_Balance_root_asymptotics
-- name    : BOLDSelect.Balance.root_asymptotics
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T22:53:40.816158+00:00
-- url     : https://prove2.me/theorems/dd3fdf04-cb70-5628-91f4-3342dc2bd4d2
-- title:
--   Asymptotics of the solution of (10) against a frozen alternative
-- statement:
--   Work under the parameter-space convention of §2–§3 and Assumptions 1 and 3 of §4. Fix two alternatives $z,y$ with $\mu_y$ in the interior $(a_y,b_y)$ of $H_y$, and a parameter $p\in\Theta_z$ with $p\ne\mu_y$ such that $F_z(p)$ is a probability law. Let $K\in\mathbb N$. Consider sequences $N^n\in\mathbb N$, $t^n\in\Theta_y$ and $u^n\in\mathbb R$ such that
--
--   1. $N^n\to\infty$ and $t^n\to\mu_y$;
--   2. eventually $u^n$ lies between $t^n$ and $p$ and solves
--
--   $$N^n D_y(u^n;t^n)+K\,D_z(u^n;p)=0.$$
--
--   Then $u^n-t^n\to0$, and there is $c>0$ such that eventually $I_z(u^n;p)\ge c$.
--
--   This is the situation in the consistency argument (§4, proof of Theorem 1). There an alternative $z$ has been sampled only $K$ times, so its sample mean is frozen at $p$, while $y$ is sampled infinitely often, with $t^n=\theta^n_y\to\mu_y$. Then $u^n$ is the solution $u^n_{z,y}$ (or $u^n_{y,z}$) of (10). The point solving (10) is pulled to the sample mean of the heavily sampled alternative, while the rate of the frozen alternative at that point stays bounded away from zero.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §3 p. 3372 eq. (10); §4 pp. 3373-3374, Assumptions 1 and 3 and the proof of Theorem 1

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace BOLDSelect.Balance

theorem root_asymptotics {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (μ : Fin M → ℝ)
    (Θ : Fin M → Set ℝ) (a b : Fin M → ℝ) (hΘ : ParameterSpace Fam μ Θ a b)
    (hA1 : Assumption1 Fam a b) (hA3 : Assumption3 Fam) (z y : Fin M)
    (hμy : μ y ∈ Ioo (a y) (b y)) (p : ℝ) (hP : IsProbabilityMeasure (Fam z p)) (hp : p ∈ Θ z)
    (hne : p ≠ μ y) (K : ℕ) (N : ℕ → ℕ) (t u : ℕ → ℝ) (ht : ∀ n, t n ∈ Θ y)
    (hN : Tendsto N atTop atTop) (htl : Tendsto t atTop (𝓝 (μ y)))
    (hu : ∀ᶠ n in atTop, u n ∈ uIcc (t n) p ∧
      (N n : ℝ) * rateD Fam y (u n) (t n) + (K : ℝ) * rateD Fam z (u n) p = 0) :
    Tendsto (fun n => u n - t n) atTop (𝓝 0) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c ≤ (rateI Fam z (u n) p).toReal := by sorry

end BOLDSelect.Balance
