-- Prove2me | Theorems.hex_df.hex_d1.Thm_BOLDSelect_Balance_root_stability_gamma
-- name    : BOLDSelect.Balance.root_stability_gamma
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T16:42:34.178478+00:00
-- url     : https://prove2.me/theorems/dfd10621-24cc-530b-876d-507f0566844e
-- title:
--   Gamma: stability of the BOLD root $u_{x,y}$ of (10)
-- statement:
--   For gamma sampling distributions, the solution $u_{x,y}$ of equation (10) moves only slightly when the sample sizes grow by a few samples and the sample means change slightly. The bound is measured on the reciprocal scale.
--
--   Let alternative $z$ have gamma outputs with shape $k_z>0$ (the member with mean $\theta>0$ is $\mathrm{Gamma}(k_z,\text{rate }k_z/\theta)$). Let $N\le N'$ be two vectors of sample counts, compared at $x$ and $y$, with $N_x+N_y\ge1$. Let $\theta,\theta'$ be two vectors of sample means, positive at $x$ and $y$. Write $u_{x,y}(N,\theta)$ for the solution of (10). Then
--   $$
--   \Big|\frac1{u_{x,y}(N',\theta')}-\frac1{u_{x,y}(N,\theta)}\Big|\le\max\Big(\Big|\frac1{\theta'_x}-\frac1{\theta_x}\Big|,\Big|\frac1{\theta'_y}-\frac1{\theta_y}\Big|\Big)+\frac{(N'_x-N_x)k_x+(N'_y-N_y)k_y}{N_xk_x+N_yk_y}\,\Big|\frac1{\theta_x}-\frac1{\theta_y}\Big| .
--   $$
--
--   This is the gamma-family form of the second step in the proof outline of Theorem 3 (p. 3375). If $m=O(\sqrt{n\log\log n})$ new samples arrive and the sample means move by $O(\sqrt{\log\log n/n})$, then $u^n_{x^*,x}$ and $u^{n+m}_{x^*,x}$ differ by $O(\sqrt{\log\log n/n})$ as long as both counts are of order $n$. It parallels the normal-family statement `root_stability_gaussian`. The reason is that $1/u_{x,y}$ is the $(N_xk_x,N_yk_y)$-weighted average of $1/\theta_x$ and $1/\theta_y$.
--
--   **Formalization Note** `root Fam N θ x y` is the platform's solution of (10) in `uIcc (θ x) (θ y)`; its closed form is `root_gamma`. Counts are natural numbers cast to $\mathbb R$.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 3 eq. (10) and Section 4, p. 3375, proof outline of Theorem 3: small changes from time n to n+m produce small changes from u^n_(x*,x) to u^(n+m)_(x*,x); gamma family analogue of root_stability_gaussian

import Theorems.hex_0e.hex_f4.Thm_BOLDSelect_Balance_root_gamma

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace BOLDSelect.Balance

theorem root_stability_gamma {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (k : Fin M → ℝ)
    (hk : ∀ x, 0 < k x)
    (hFam : ∀ x θ, Fam x θ = if 0 < θ then gammaMeasure (k x) (k x / θ) else Measure.dirac θ)
    (N N' : Fin M → ℕ) (θ θ' : Fin M → ℝ) (x y : Fin M)
    (hθx : 0 < θ x) (hθy : 0 < θ y) (hθx' : 0 < θ' x) (hθy' : 0 < θ' y)
    (hN : 0 < N x + N y) (hNx : N x ≤ N' x) (hNy : N y ≤ N' y) :
    |1 / root Fam N' θ' x y - 1 / root Fam N θ x y| ≤
      max |1 / θ' x - 1 / θ x| |1 / θ' y - 1 / θ y| +
        (((N' x : ℝ) - N x) * k x + ((N' y : ℝ) - N y) * k y) /
          ((N x : ℝ) * k x + (N y : ℝ) * k y) * |1 / θ x - 1 / θ y| := by sorry

end BOLDSelect.Balance
