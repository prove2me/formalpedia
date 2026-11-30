-- Prove2me | Theorems.hex_e5.hex_eb.Thm_RobustOpt2009_RobustMDP_RobustDP_entropy_level_monotone
-- name    : RobustOpt2009.RobustMDP.RobustDP.entropy_level_monotone
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:35:24.134137+00:00
-- url     : https://prove2.me/theorems/e5eb51f9-3b3e-5a16-ab99-e93f8c6f2405
-- title:
--   Entropy model: robust value is monotone in the uncertainty level and nominal at level 0
-- statement:
--   For the entropy uncertainty model, the robust value of Theorem 13.3.1 is nondecreasing in the uncertainty level. At level $0$ it reduces to the classical (nominal) Bellman recursion under the reference transition law.
--
--   Let $M$ and $M'$ be finite-horizon robust Markov decision models with the same costs and terminal costs. Fix reference distributions $q_t(i,a)\in\Delta_n$ with $q_t(i,a)(j)>0$. Suppose the uncertainty sets are entropy models (Section 13.2.1(d)) with levels $\rho_t(i,a)\le\rho'_t(i,a)$:
--
--   $$
--   \mathcal P_t(i,a)=\{p\in\Delta_n: D(p\|q_t(i,a))\le\rho_t(i,a)\},\qquad\mathcal P'_t(i,a)=\{p\in\Delta_n: D(p\|q_t(i,a))\le\rho'_t(i,a)\}.
--   $$
--
--   Then:
--
--   1. $v^*_t\le v'^{*}_t$ componentwise for all $t$: a larger uncertainty level never decreases the robust cost-to-go;
--   2. if $\rho\equiv0$, the robust recursion (13.3.1) becomes the nominal dynamic programming recursion
--   $$
--   v^*_t(i)=\min_a\Big[c_t(i,a)+\sum_jq_t(i,a)(j)\,v^*_{t+1}(j)\Big],\qquad t<N.
--   $$
--
--   This makes precise the role of $\rho$ as "the uncertainty level". The nominal model is the case $\rho=0$, and raising $\rho$ moves the robust value monotonically away from it.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Section 13.2.1 items (c)-(d) ('rho >= 0 is the uncertainty level'; 'when rho = 0, the set P(rho) becomes the singleton {q}'), pp. 347-348; Theorem 13.3.1, recursion (13.3.1), pp. 349-350. https://doi.org/10.1515/9781400831050

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust

namespace RobustOpt2009.RobustMDP.RobustDP

theorem entropy_level_monotone {n m N : ℕ} (M M' : Robust.Model n m N)
    (hD : M'.toData = M.toData) (q : Robust.Transition n m N)
    (hq : ∀ t i a, q t i a ∈ stdSimplex ℝ (Fin n)) (hqpos : ∀ t i a j, 0 < q t i a j)
    (ρ ρ' : Fin N → Fin n → Fin m → ℝ) (hρ : ∀ t i a, ρ t i a ≤ ρ' t i a)
    (hM : ∀ t i a, M.rows t i a = {p | p ∈ stdSimplex ℝ (Fin n) ∧
      ∑ j, p j * Real.log (p j / q t i a j) ≤ ρ t i a})
    (hM' : ∀ t i a, M'.rows t i a = {p | p ∈ stdSimplex ℝ (Fin n) ∧
      ∑ j, p j * Real.log (p j / q t i a j) ≤ ρ' t i a}) :
    (∀ t : ℕ, Robust.robustValue M t ≤ Robust.robustValue M' t) ∧
    ((∀ t i a, ρ t i a = 0) → ∀ (t : ℕ) (h : t < N) (i : Fin n),
      Robust.robustValue M t i =
        ⨅ a : Fin m, (M.cost ⟨t, h⟩ i a + ∑ j, q ⟨t, h⟩ i a j * Robust.robustValue M (t + 1) j)) := by
  sorry

end RobustOpt2009.RobustMDP.RobustDP
