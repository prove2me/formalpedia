-- Prove2me | Theorems.hex_dc.hex_e2.Thm_RobustOpt2009_RobustMDP_RobustDP_finite_pinsker
-- name    : RobustOpt2009.RobustMDP.RobustDP.finite_pinsker
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:48:06.392176+00:00
-- url     : https://prove2.me/theorems/dce2bea0-6f64-4dda-9f47-40077cb1cd64
-- title:
--   Pinsker's inequality on a finite alphabet: $\|p-q\|_1^2 \le 2D(p\|q)$
-- statement:
--   Pinsker's inequality for distributions on a finite set, and its consequence for the entropy uncertainty model: KL balls are contained in $\ell_1$ balls.
--
--   Let $p,q\in\Delta_n$ be probability distributions on $\{1,\dots,n\}$ with $q_j>0$ for all $j$, and let
--   $$
--   D(p\|q)=\sum_{j=1}^np_j\ln\frac{p_j}{q_j}
--   $$
--   be the Kullback–Leibler divergence. Then
--   $$
--   \Big(\sum_{j=1}^n|p_j-q_j|\Big)^2\ \le\ 2\,D(p\|q).
--   $$
--
--   Consequently, the entropy uncertainty model (d) of Section 13.2, $\mathcal P(\rho)=\{p\in\Delta_n: D(p\|q)\le\rho\}$, is contained in the $\ell_1$-ball of radius $\sqrt{2\rho}$ around the reference distribution $q$. Combined with the sensitivity of the robust Bellman recursion to the uncertainty sets, this bounds how far the entropy-model Robust Counterpart can be from the nominal problem: by at most $\sqrt{2\rho}$ times a bound on the value function, per remaining stage.
--
--   **Formalization Note** Lean's convention $\ln 0=0$ gives the standard $0\ln0=0$ for coordinates with $p_j=0$.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Section 13.2, uncertainty model (d) 'entropy model' with the Kullback-Leibler divergence D(p||q), p. 348. Pinsker's inequality: T. Cover, J. Thomas, Elements of Information Theory, 2nd ed., Lemma 11.6.1. https://doi.org/10.1515/9781400831050

import Mathlib

namespace RobustOpt2009.RobustMDP.RobustDP

theorem finite_pinsker {n : ℕ} (p q : Fin n → ℝ) (hp : p ∈ stdSimplex ℝ (Fin n))
    (hq : q ∈ stdSimplex ℝ (Fin n)) (hqpos : ∀ j, 0 < q j) :
    (∑ j, |p j - q j|) ^ 2 ≤ 2 * ∑ j, p j * Real.log (p j / q j) := by
  sorry

end RobustOpt2009.RobustMDP.RobustDP
