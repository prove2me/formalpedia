-- Prove2me | Theorems.hex_ea.hex_88.Thm_BOLDSelect_Balance_balanceTerm_uniform_continuity
-- name    : BOLDSelect.Balance.balanceTerm_uniform_continuity
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T00:46:17.882161+00:00
-- url     : https://prove2.me/theorems/ea8809af-260f-5a96-9a4a-35fc6f37a94d
-- title:
--   Uniform continuity of the balance term $I_x(u_{x,y})/I_y(u_{x,y})$ under strict convexity
-- statement:
--   Let $x$ and $y$ be two alternatives with $\mu_y<\mu_x$, both means interior to their intervals $H_x,H_y$, and let Assumption 2 hold. Assume moreover that every $u\mapsto D_z(u;q)$ is strictly increasing on the effective domain ($q\in\Theta_z$), i.e. the rate functions are strictly convex. This makes the solution $u_{x,y}$ of (10) unique. Fix $0<\lambda_0\le\lambda_1<1$.
--
--   For sample sizes $N$ write $\lambda(N)=N_y/(N_x+N_y)$ for the share of $y$, and
--   $$
--   T(N,\theta)=\frac{I_x(u_{x,y};\theta_x)}{I_y(u_{x,y};\theta_y)}
--   $$
--   for the corresponding term of (12) with $b=x$.
--
--   Then there is $r>0$ such that $T$ is uniformly continuous in $(\lambda(N),\theta_x,\theta_y)$ on the region
--   $$
--   \lambda(N)\in[\lambda_0,\lambda_1],\qquad |\theta_x-\mu_x|\le r,\qquad |\theta_y-\mu_y|\le r .
--   $$
--   That is, for every $\varepsilon>0$ there is $\eta>0$ such that $T(N,\theta)\le T(N',\theta')+\varepsilon$ whenever both states lie in the region and $\lambda(N),\lambda(N')$, $\theta_x,\theta'_x$, and $\theta_y,\theta'_y$ are each within $\eta$ of one another.
--
--   In the paper's discussion of Theorem 3, "small" changes of the state from time $n$ to $n+m$ produce "small" changes of $u_{x^*,x}$ and hence of $\Delta^n$. This lemma is the precise form of that continuity under the uniqueness that the paper asserts on p. 3371. Without strict convexity the solution of (10) can jump and the statement fails.
--
--   **Formalization Note** Terms are computed in $[0,\infty]$ as in `balanceSum`; in the region they are finite and the denominator is positive.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §3 eq. (10)-(12), pp. 3371-3372 (uniqueness asserted p. 3371); §4 discussion of Theorem 3, p. 3374 ('small changes ... produce small incremental changes')

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace BOLDSelect.Balance

theorem balanceTerm_uniform_continuity {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ)) (μ : Fin M → ℝ)
    (Θ : Fin M → Set ℝ) (a b : Fin M → ℝ) (hΘ : ParameterSpace Fam μ Θ a b)
    (hA2 : Assumption2 Fam a b)
    (hS : ∀ z, ∀ q ∈ Θ z, ∀ u v, (u, q) ∈ effDom Fam z → (v, q) ∈ effDom Fam z → u < v →
      rateD Fam z u q < rateD Fam z v q)
    (x y : Fin M) (hxy : μ y < μ x) (hμx : μ x ∈ Ioo (a x) (b x))
    (hμy : μ y ∈ Ioo (a y) (b y)) (l0 l1 : ℝ) (hl0 : 0 < l0) (hl1 : l1 < 1) :
    ∃ r > 0, ∀ ε > 0, ∃ η > 0, ∀ (N N' : Fin M → ℕ) (θ θ' : Fin M → ℝ),
      θ x ∈ Icc (μ x - r) (μ x + r) → θ y ∈ Icc (μ y - r) (μ y + r) →
      θ' x ∈ Icc (μ x - r) (μ x + r) → θ' y ∈ Icc (μ y - r) (μ y + r) →
      (N y : ℝ) / (N x + N y) ∈ Icc l0 l1 → (N' y : ℝ) / (N' x + N' y) ∈ Icc l0 l1 →
      |(N y : ℝ) / (N x + N y) - (N' y : ℝ) / (N' x + N' y)| < η →
      |θ x - θ' x| < η → |θ y - θ' y| < η →
      rateE Fam x (root Fam N θ x y) (θ x) / rateE Fam y (root Fam N θ x y) (θ y) ≤
        rateE Fam x (root Fam N' θ' x y) (θ' x) / rateE Fam y (root Fam N' θ' x y) (θ' y) +
          ENNReal.ofReal ε := by sorry

end BOLDSelect.Balance
