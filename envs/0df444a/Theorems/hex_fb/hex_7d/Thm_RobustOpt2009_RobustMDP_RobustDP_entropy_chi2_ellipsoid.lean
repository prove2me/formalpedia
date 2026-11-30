-- Prove2me | Theorems.hex_fb.hex_7d.Thm_RobustOpt2009_RobustMDP_RobustDP_entropy_chi2_ellipsoid
-- name    : RobustOpt2009.RobustMDP.RobustDP.entropy_chi2_ellipsoid
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:15:28.640152+00:00
-- url     : https://prove2.me/theorems/fb7d2cfa-71c4-4d70-8175-dddaad8131dd
-- title:
--   KL ≤ χ²: the diagonal ellipsoidal model lies inside the entropy model
-- statement:
--   The Kullback–Leibler divergence of the entropy model is bounded by the $\chi^2$-divergence, which is a quadratic form in $p-q$. Consequently, the ellipsoidal model with the diagonal weight matrix $H=\mathrm{diag}(1/q)$ is an inner approximation of the entropy model with the same radius.
--
--   Let $q\in\Delta_n$ with $q(j)>0$ for all $j$, and let $\rho\in\mathbb R$. Then:
--
--   1. for every $p\in\Delta_n$ (with $0\ln0=0$),
--   $$
--   D(p\|q)=\sum_jp(j)\ln\frac{p(j)}{q(j)}\ \le\ \chi^2(p\|q)=\sum_j\frac{(p(j)-q(j))^2}{q(j)};
--   $$
--   2. the ellipsoidal model (e) with $H=\mathrm{diag}(1/q(1),\dots,1/q(n))$ and radius $\sqrt{\rho}$ (for $\rho\ge0$) is contained in the entropy model (d) with level $\rho$:
--   $$
--   \{p\in\Delta_n:(p-q)^TH(p-q)\le\rho\}\ \subseteq\ \{p\in\Delta_n:D(p\|q)\le\rho\}.
--   $$
--
--   Section 13.2.1 notes that ellipsoidal models arise from second-order approximations of the (log-)likelihood. Near $q$, both divergences behave like a multiple of the quadratic form $\sum_j(p(j)-q(j))^2/q(j)$. Item 2 shows that this quadratic ellipsoid always lies inside the entropy set of the same level. A robust policy computed with it therefore guards against a subset of the entropy model's distributions, which makes it an optimistic (inner) approximation.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Section 13.2.1 'Uncertainty Models', items (d) entropy model and (e) ellipsoidal model; Example 13.2.1 ('Ellipsoidal models can then be derived by a second-order approximation to the log-likelihood function'), pp. 347-348. https://doi.org/10.1515/9781400831050

import Mathlib

namespace RobustOpt2009.RobustMDP.RobustDP

theorem entropy_chi2_ellipsoid {n : ℕ} (q : Fin n → ℝ) (hq : q ∈ stdSimplex ℝ (Fin n))
    (hqpos : ∀ j, 0 < q j) (ρ : ℝ) :
    (∀ p ∈ stdSimplex ℝ (Fin n),
      ∑ j, p j * Real.log (p j / q j) ≤ ∑ j, (p j - q j) ^ 2 / q j) ∧
    {p : Fin n → ℝ | p ∈ stdSimplex ℝ (Fin n) ∧ ∑ j, (p j - q j) ^ 2 / q j ≤ ρ} ⊆
      {p : Fin n → ℝ | p ∈ stdSimplex ℝ (Fin n) ∧ ∑ j, p j * Real.log (p j / q j) ≤ ρ} := by
  sorry

end RobustOpt2009.RobustMDP.RobustDP
