-- Prove2me | Theorems.hex_f4.hex_6d.Thm_RobustOpt2009_RobustMDP_RobustDP_ellipsoid_row_max_exact
-- name    : RobustOpt2009.RobustMDP.RobustDP.ellipsoid_row_max_exact
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:26:01.028135+00:00
-- url     : https://prove2.me/theorems/f46d6d1a-7679-526f-8ee0-1ad9707c81f7
-- title:
--   Exact worst-case expectation over an ellipsoidal uncertainty set
-- statement:
--   Exact closed-form value of the worst-case expectation over an ellipsoidal uncertainty set, when the maximizing direction stays in the probability simplex.
--
--   Let $q\in\mathbb R^n$ with $\sum_jq_j=1$, let $H\succ0$ be a symmetric positive definite matrix, $\rho\ge0$, and consider the ellipsoidal model (e) of Section 13.2,
--   $$
--   \mathcal P(\rho)=\big\{p\in\Delta_n:\ (p-q)^TH(p-q)\le\rho^2\big\}.
--   $$
--   Let $v\in\mathbb R^n$ be a value vector, and let $\kappa\in\mathbb R$ and $y\in\mathbb R^n$ satisfy
--   $$
--   Hy=v-\kappa\mathbf 1,\qquad \mathbf 1^Ty=0,
--   $$
--   so that $y=H^{-1}(v-\kappa\mathbf 1)$ with $\kappa$ chosen to make $y$ sum to zero. Set $B=y^THy$. If the candidate distribution
--   $$
--   p^\star=q+\frac{\rho}{\sqrt B}\,y
--   $$
--   has nonnegative entries (with the convention $\rho/\sqrt B=0$ when $B=0$), then $p^\star\in\mathcal P(\rho)$, and the maximum of $p\mapsto p^Tv$ over $\mathcal P(\rho)$ is attained at $p^\star$:
--   $$
--   \max_{p\in\mathcal P(\rho)}p^Tv\;=\;q^Tv+\rho\sqrt{y^THy}.
--   $$
--
--   This identifies the inner maximization of the robust Bellman recursion (13.3.1) in closed form for the ellipsoidal model whenever the uncertainty ellipsoid is not cut by the boundary of the simplex in the worst-case direction, for example when $\rho$ is small relative to the entries of $q$. The worst-case distribution shifts probability mass from $q$ along $H^{-1}(v-\kappa\mathbf 1)$, toward the states with high cost-to-go.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Section 13.2, uncertainty model (e) 'ellipsoidal model', p. 348; inner maximization in recursion (13.3.1), p. 349; Section 13.3.1 'Tractability Issues', p. 351. https://doi.org/10.1515/9781400831050

import Mathlib

namespace RobustOpt2009.RobustMDP.RobustDP

theorem ellipsoid_row_max_exact {n : ℕ} (q v y : Fin n → ℝ) (κ ρ : ℝ) (hρ : 0 ≤ ρ)
    (hq : ∑ j, q j = 1) (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.PosDef)
    (hy : ∀ i, ∑ j, H i j * y j = v i - κ) (hy0 : ∑ j, y j = 0)
    (hpos : ∀ j, 0 ≤ q j + ρ * y j / Real.sqrt (∑ i, ∑ k, y i * H i k * y k)) :
    IsGreatest ((fun p : Fin n → ℝ => ∑ j, p j * v j) ''
        {p : Fin n → ℝ | p ∈ stdSimplex ℝ (Fin n) ∧
          ∑ i, ∑ j, (p i - q i) * H i j * (p j - q j) ≤ ρ ^ 2})
      (∑ j, q j * v j + ρ * Real.sqrt (∑ i, ∑ j, y i * H i j * y j)) := by
  sorry

end RobustOpt2009.RobustMDP.RobustDP
