-- Prove2me | Theorems.hex_dd.hex_8f.Thm_BOLDSelect_Balance_balanceTerm_representation_poisson
-- name    : BOLDSelect.Balance.balanceTerm_representation_poisson
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T18:43:45.422439+00:00
-- url     : https://prove2.me/theorems/dd8f2154-c399-5652-ad31-625b08ce2508
-- title:
--   Poisson: the balance term and $\Gamma/N_x$ are continuous increasing functions of the sampling share
-- statement:
--   For Poisson outputs, near the true means, both the balance term of (12) and the normalized rate $\Gamma_{x,y}/N_x$ of (11) depend on the sample sizes only through the share $\lambda$ of $y$, and they do so continuously and strictly increasingly.
--
--   Let every alternative have Poisson outputs, so that $I(u;\theta)=\psi(u,\theta)=u\log(u/\theta)-u+\theta$ for $u,\theta>0$. Let $x$ and $y$ be two alternatives with true means $0<\mu_y<\mu_x$, and fix $0<\lambda_0\le\lambda_1<1$. Then there are $r>0$ and two real functions $T$ and $G$ of $(\lambda,s,t)$ with the following properties on the compact region
--
--   $$
--   K=[\lambda_0,\lambda_1]\times[\mu_x-r,\mu_x+r]\times[\mu_y-r,\mu_y+r].
--   $$
--
--   1. $T$ and $G$ are continuous and nonnegative on $K$.
--   2. Both are strictly increasing in $\lambda$: if $(\lambda,s,t)\in K$ and $\lambda<\lambda'\le\lambda_1$, then $T(\lambda,s,t)<T(\lambda',s,t)$ and $G(\lambda,s,t)<G(\lambda',s,t)$.
--   3. For all sample sizes $N$ and means $\theta$ with $(\lambda,\theta_x,\theta_y)\in K$, where $\lambda=N_y/(N_x+N_y)$,
--
--   $$
--   \frac{I_x(u_{x,y};\theta_x)}{I_y(u_{x,y};\theta_y)}=T(\lambda,\theta_x,\theta_y),\qquad \Gamma_{x,y}=N_x\,G(\lambda,\theta_x,\theta_y).
--   $$
--
--   This scale invariance underlies the paper's arguments for Theorems 3 and 4 (pp. 3374–3375): sampling decisions affect these quantities only through the shares. It is the Poisson case of the platform's general result `balanceTerm_representation`, which needs parameter-space and strict-convexity hypotheses that Poisson outputs do not satisfy in the platform's formulation.
--
--   **Formalization Note** Explicitly, $g=\exp((1-\lambda)\log s+\lambda\log t)$, $T=\psi(g,s)/\psi(g,t)$ and $G=\psi(g,s)+\frac{\lambda}{1-\lambda}\psi(g,t)$. Terms are computed in $[0,\infty]$, as in `balanceSum` and `gammaRate`. The family is $\theta\mapsto\mathrm{Poisson}(\theta)$, pushed forward to $\mathbb R$.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 3, pp. 3371-3372, eqs. (10)-(13); Section 4, pp. 3374-3375, discussions of Theorems 3 and 4; Poisson family

import Theorems.hex_8d.hex_31.Thm_BOLDSelect_Balance_rateI_poisson
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem balanceTerm_representation_poisson {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (x y : Fin M) (μx μy : ℝ) (hμy : 0 < μy) (hxy : μy < μx) (l0 l1 : ℝ) (hl0 : 0 < l0)
    (hl1 : l1 < 1) :
    ∃ r > 0, ∃ T G : ℝ × ℝ × ℝ → ℝ,
      ContinuousOn T (Icc l0 l1 ×ˢ (Icc (μx - r) (μx + r) ×ˢ Icc (μy - r) (μy + r))) ∧
      ContinuousOn G (Icc l0 l1 ×ˢ (Icc (μx - r) (μx + r) ×ˢ Icc (μy - r) (μy + r))) ∧
      (∀ p ∈ Icc l0 l1 ×ˢ (Icc (μx - r) (μx + r) ×ˢ Icc (μy - r) (μy + r)),
        ∀ l' ∈ Icc l0 l1, p.1 < l' → T p < T (l', p.2.1, p.2.2) ∧ G p < G (l', p.2.1, p.2.2)) ∧
      (∀ p ∈ Icc l0 l1 ×ˢ (Icc (μx - r) (μx + r) ×ˢ Icc (μy - r) (μy + r)), 0 ≤ T p ∧ 0 ≤ G p) ∧
      ∀ (N : Fin M → ℕ) (θ : Fin M → ℝ), θ x ∈ Icc (μx - r) (μx + r) →
        θ y ∈ Icc (μy - r) (μy + r) → (N y : ℝ) / (N x + N y) ∈ Icc l0 l1 →
        rateE Fam x (root Fam N θ x y) (θ x) / rateE Fam y (root Fam N θ x y) (θ y) =
          ENNReal.ofReal (T ((N y : ℝ) / (N x + N y), θ x, θ y)) ∧
        gammaRate Fam N θ x y = ENNReal.ofReal ((N x : ℝ) * G ((N y : ℝ) / (N x + N y), θ x, θ y)) := by sorry

end BOLDSelect.Balance
