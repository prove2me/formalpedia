-- Prove2me | Theorems.hex_e5.hex_26.Thm_RobustOpt2009_RobustMDP_RobustDP_likelihood_worst_case_reachable
-- name    : RobustOpt2009.RobustMDP.RobustDP.likelihood_worst_case_reachable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:31:02.651739+00:00
-- url     : https://prove2.me/theorems/e52655a0-8053-5475-bbf8-4b8ad6050712
-- title:
--   Likelihood-model worst case is attained for every positive level
-- statement:
--   The worst case of the likelihood uncertainty model is attained by an explicit one-parameter distribution for every positive level.
--
--   Let $q\in\Delta_n$ with $q_j>0$ for all $j$, let $v\in\mathbb R^n$ be non-constant, and let $\rho>0$. Then there is $\mu>\max_jv_j$ such that
--   $$
--   \max\Big\{\sum_jp_jv_j:\ p\in\Delta_n,\ p>0,\ \sum_jq_j\ln\frac{q_j}{p_j}\le\rho\Big\}=\mu-\frac{1}{S(\mu)},\qquad S(\mu)=\sum_k\frac{q_k}{\mu-v_k}.
--   $$
--   The maximum is attained at $p_j=q_j/\big(S(\mu)(\mu-v_j)\big)$.
--
--   For the likelihood model of Section 13.2(c), the inner maximization of the robust Bellman recursion (13.3.1) is therefore always solved by a one-dimensional search, with no reachability assumption on $\rho$. When $v$ is constant, the inner maximum is trivially that constant.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Section 13.2, uncertainty model (c) 'likelihood model', pp. 347-348; worst-case nature rule (13.3.3), p. 350; Section 13.3.1 'Tractability Issues', p. 351. https://doi.org/10.1515/9781400831050

import Mathlib

namespace RobustOpt2009.RobustMDP.RobustDP

theorem likelihood_worst_case_reachable {n : ℕ} (q : Fin n → ℝ) (hq : q ∈ stdSimplex ℝ (Fin n))
    (hqpos : ∀ j, 0 < q j) (v : Fin n → ℝ) (ρ : ℝ) (hρ : 0 < ρ) (hnc : ∃ j k, v j ≠ v k) :
    ∃ μ, (∀ j, v j < μ) ∧
      IsGreatest ((fun p : Fin n → ℝ => ∑ j, p j * v j) ''
          {p | p ∈ stdSimplex ℝ (Fin n) ∧ (∀ j, 0 < p j) ∧ ∑ j, q j * Real.log (q j / p j) ≤ ρ})
        (μ - 1 / ∑ k, q k / (μ - v k)) := by
  sorry

end RobustOpt2009.RobustMDP.RobustDP
