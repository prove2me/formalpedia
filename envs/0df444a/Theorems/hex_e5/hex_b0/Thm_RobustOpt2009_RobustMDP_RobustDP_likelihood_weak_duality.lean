-- Prove2me | Theorems.hex_e5.hex_b0.Thm_RobustOpt2009_RobustMDP_RobustDP_likelihood_weak_duality
-- name    : RobustOpt2009.RobustMDP.RobustDP.likelihood_weak_duality
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:32:58.315661+00:00
-- url     : https://prove2.me/theorems/e5b09914-758c-5c7d-ae23-7f42f09282cd
-- title:
--   Dual bound for the worst-case expectation over a likelihood uncertainty set
-- statement:
--   A dual upper bound for the inner maximization in the robust Bellman recursion under the likelihood uncertainty model (13.2.1).
--
--   Let $q\in\Delta_n$ be a reference distribution with $q_j>0$ for all $j$, let $\rho\in\mathbb R$, and consider the likelihood model
--   $$
--   \mathcal P(\rho)=\Big\{p\in\Delta_n,\ p>0:\ L(p)=\sum_{j=1}^nq_j\ln\frac{q_j}{p_j}\le\rho\Big\}.
--   $$
--   Let $v\in\mathbb R^n$ be a value vector, let $\eta>0$, and let $\mu$ be any number with $\mu>v_j$ for all $j$. Then every $p\in\mathcal P(\rho)$ satisfies
--   $$
--   \sum_jp_jv_j\ \le\ \mu+\eta(\rho-1)+\eta\sum_{j=1}^nq_j\ln\frac{\eta}{\mu-v_j}.
--   $$
--   Consequently
--   $$
--   \max_{p\in\mathcal P(\rho)}p^Tv\ \le\ \inf_{\eta>0,\ \mu>\max_jv_j}\Big[\mu+\eta(\rho-1)+\eta\sum_jq_j\ln\frac{\eta}{\mu-v_j}\Big].
--   $$
--
--   In the robust Bellman recursion (13.3.1), each step requires maximizing $p\mapsto p^Tv_{t+1}$ over the uncertainty sets. For the likelihood model, this bound replaces the $n$-dimensional maximization by a two-dimensional convex minimization over the multipliers $(\eta,\mu)$ of the likelihood and normalization constraints. Each feasible pair gives a valid conservative estimate of the worst-case expected cost-to-go.
--
--   **Formalization Note** The positivity $p>0$ is part of the set, so that $\ln(q_j/p_j)$ is the genuine logarithm.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Section 13.2, uncertainty model (c) 'likelihood model' (13.2.1), p. 347; inner maximization in recursion (13.3.1), p. 349; Section 13.3.1 'Tractability Issues', p. 351. https://doi.org/10.1515/9781400831050

import Mathlib

namespace RobustOpt2009.RobustMDP.RobustDP

theorem likelihood_weak_duality {n : ℕ} (q : Fin n → ℝ) (hq : q ∈ stdSimplex ℝ (Fin n))
    (hqpos : ∀ j, 0 < q j) (ρ η μ : ℝ) (hη : 0 < η) (v : Fin n → ℝ) (hμ : ∀ j, v j < μ) :
    ∀ p ∈ {p : Fin n → ℝ | p ∈ stdSimplex ℝ (Fin n) ∧ (∀ j, 0 < p j) ∧
        ∑ j, q j * Real.log (q j / p j) ≤ ρ},
      ∑ j, p j * v j ≤ μ + η * (ρ - 1) + η * ∑ j, q j * Real.log (η / (μ - v j)) := by
  sorry

end RobustOpt2009.RobustMDP.RobustDP
