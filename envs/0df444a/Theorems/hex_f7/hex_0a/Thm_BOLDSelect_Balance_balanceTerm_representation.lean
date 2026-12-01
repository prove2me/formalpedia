-- Prove2me | Theorems.hex_f7.hex_0a.Thm_BOLDSelect_Balance_balanceTerm_representation
-- name    : BOLDSelect.Balance.balanceTerm_representation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T01:28:21.85993+00:00
-- url     : https://prove2.me/theorems/f70a385f-c42b-5d6a-8a96-31dfab47dd40
-- title:
--   Balance term and $\Gamma_{x,y}/N_x$ as continuous increasing functions of the share
-- statement:
--   Let $x$ and $y$ be two alternatives with $\mu_y<\mu_x$, both means interior to their intervals $H_x,H_y$, and let Assumption 2 hold. Assume moreover that every $u\mapsto D_z(u;q)$ is strictly increasing on the effective domain ($q\in\Theta_z$), i.e. the rate functions are strictly convex, so that the solution $u_{x,y}$ of (10) is unique. Fix $0<\lambda_0\le\lambda_1<1$.
--
--   Then there are $r>0$ and two real functions $T$ and $G$ of $(\lambda,s,t)$ with the following properties on the compact region
--   $$
--   K=[\lambda_0,\lambda_1]\times[\mu_x-r,\mu_x+r]\times[\mu_y-r,\mu_y+r].
--   $$
--
--   1. $T$ and $G$ are continuous and nonnegative on $K$.
--   2. Both are strictly increasing in $\lambda$: if $(\lambda,s,t)\in K$ and $\lambda<\lambda'\le\lambda_1$, then $T(\lambda,s,t)<T(\lambda',s,t)$ and $G(\lambda,s,t)<G(\lambda',s,t)$.
--   3. For all sample sizes $N$ and means $\theta$ with $(\lambda,\theta_x,\theta_y)\in K$, where $\lambda=N_y/(N_x+N_y)$,
--   $$
--   \frac{I_x(u_{x,y};\theta_x)}{I_y(u_{x,y};\theta_y)}=T(\lambda,\theta_x,\theta_y),\qquad \Gamma_{x,y}=N_x\,G(\lambda,\theta_x,\theta_y).
--   $$
--
--   In words, near the true means, both the balance term of (12) and the normalized rate $\Gamma_{x,y}/N_x$ of (11) depend on the sample sizes only through the share $\lambda$ of $y$, continuously and strictly increasingly. This scale invariance underlies the paper's arguments for Theorems 3 and 4: sampling decisions affect these quantities only through the shares.
--
--   **Formalization Note** Explicitly, $G(\lambda,s,t)=I_x(g;s)+\frac{\lambda}{1-\lambda}I_y(g;t)$ and $T=I_x(g;s)/I_y(g;t)$, where $g$ is the unique zero of $(1-\lambda)D_x(\cdot;s)+\lambda D_y(\cdot;t)$ on $[t,s]$. Terms are computed in $[0,\infty]$ as in `balanceSum` and `gammaRate`.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §3 eq. (10)-(13), pp. 3371-3372 (uniqueness asserted p. 3371); §4 discussions of Theorems 3 and 4, pp. 3374-3375

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace BOLDSelect.Balance

theorem balanceTerm_representation {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ)) (μ : Fin M → ℝ)
    (Θ : Fin M → Set ℝ) (a b : Fin M → ℝ) (hΘ : ParameterSpace Fam μ Θ a b)
    (hA2 : Assumption2 Fam a b)
    (hS : ∀ z, ∀ q ∈ Θ z, ∀ u v, (u, q) ∈ effDom Fam z → (v, q) ∈ effDom Fam z → u < v →
      rateD Fam z u q < rateD Fam z v q)
    (x y : Fin M) (hxy : μ y < μ x) (hμx : μ x ∈ Ioo (a x) (b x))
    (hμy : μ y ∈ Ioo (a y) (b y)) (l0 l1 : ℝ) (hl0 : 0 < l0) (hl1 : l1 < 1) :
    ∃ r > 0, ∃ T G : ℝ × ℝ × ℝ → ℝ,
      ContinuousOn T (Icc l0 l1 ×ˢ (Icc (μ x - r) (μ x + r) ×ˢ Icc (μ y - r) (μ y + r))) ∧
      ContinuousOn G (Icc l0 l1 ×ˢ (Icc (μ x - r) (μ x + r) ×ˢ Icc (μ y - r) (μ y + r))) ∧
      (∀ p ∈ Icc l0 l1 ×ˢ (Icc (μ x - r) (μ x + r) ×ˢ Icc (μ y - r) (μ y + r)),
        ∀ l' ∈ Icc l0 l1, p.1 < l' → T p < T (l', p.2.1, p.2.2) ∧ G p < G (l', p.2.1, p.2.2)) ∧
      (∀ p ∈ Icc l0 l1 ×ˢ (Icc (μ x - r) (μ x + r) ×ˢ Icc (μ y - r) (μ y + r)), 0 ≤ T p ∧ 0 ≤ G p) ∧
      ∀ (N : Fin M → ℕ) (θ : Fin M → ℝ), θ x ∈ Icc (μ x - r) (μ x + r) →
        θ y ∈ Icc (μ y - r) (μ y + r) → (N y : ℝ) / (N x + N y) ∈ Icc l0 l1 →
        rateE Fam x (root Fam N θ x y) (θ x) / rateE Fam y (root Fam N θ x y) (θ y) =
          ENNReal.ofReal (T ((N y : ℝ) / (N x + N y), θ x, θ y)) ∧
        gammaRate Fam N θ x y = ENNReal.ofReal ((N x : ℝ) * G ((N y : ℝ) / (N x + N y), θ x, θ y)) := by sorry

end BOLDSelect.Balance
