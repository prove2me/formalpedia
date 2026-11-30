-- Prove2me | Theorems.hex_e8.hex_1f.Thm_RobustOpt2009_RobustMDP_RobustDP_interval_worstRows_explicit
-- name    : RobustOpt2009.RobustMDP.RobustDP.interval_worstRows_explicit
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:28:17.438047+00:00
-- url     : https://prove2.me/theorems/e81fec47-e114-5b15-b852-2a725a141633
-- title:
--   Interval uncertainty: explicit bang-bang worst-case nature policy satisfying (13.3.3)
-- statement:
--   For two-state interval uncertainty, the worst-case nature policy (13.3.3) of Theorem 13.3.1 can be written down explicitly.
--
--   Consider a finite-horizon robust Markov decision model with two states $\{0,1\}$, $m$ actions and horizon $N$. Its uncertainty sets are
--
--   $$
--   \mathcal P_t(i,a)=\{(p,1-p):|p-p^n_t(i,a)|\le\delta_t(i,a)\},\qquad 0\le\delta_t(i,a)\le\min\{p^n_t(i,a),1-p^n_t(i,a)\}.
--   $$
--
--   Let $v$ be the robust Bellman recursion (13.3.1). Define the nature policy
--
--   $$
--   P^*_t(i,a)=\begin{cases}\big(p^n_t(i,a)+\delta_t(i,a),\ 1-p^n_t(i,a)-\delta_t(i,a)\big), & v_{t+1}(0)\ge v_{t+1}(1),\\[2pt] \big(p^n_t(i,a)-\delta_t(i,a),\ 1-p^n_t(i,a)+\delta_t(i,a)\big), & v_{t+1}(0)<v_{t+1}(1).\end{cases}
--   $$
--
--   Then $P^*$ is admissible ($P^*_t(i,a)\in\mathcal P_t(i,a)$ for all $t,i,a$), and it satisfies rule (13.3.3). Every row $P^*_t(i,a)$ maximizes $p\mapsto p^\top v_{t+1}$ over $\mathcal P_t(i,a)$.
--
--   So in the flight example, the worst-case weather is a bang-bang policy. At every stage nature makes the more expensive weather state (relative to $v_{t+1}$) as likely as the uncertainty box allows, for every state and action.
--
--   **Formalization Note.** The policy is a `Robust.Transition 2 m N` given inline by `let`. The conclusion packages admissibility and `Robust.WorstRows` for the resulting `Robust.Nature`.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Theorem 13.3.1, worst-case nature policy (13.3.3), p. 350; Example 13.1.1 continued, p. 352 (weather uncertainty box). https://doi.org/10.1515/9781400831050

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust

namespace RobustOpt2009.RobustMDP.RobustDP

theorem interval_worstRows_explicit {m N : ℕ} (M : Robust.Model 2 m N)
    (pn δ : Fin N → Fin 2 → Fin m → ℝ)
    (hδ0 : ∀ t i a, 0 ≤ δ t i a) (hδ1 : ∀ t i a, δ t i a ≤ pn t i a)
    (hδ2 : ∀ t i a, δ t i a ≤ 1 - pn t i a)
    (hrows : ∀ t i a, M.rows t i a = {p | |p 0 - pn t i a| ≤ δ t i a ∧ p 1 = 1 - p 0}) :
    let P : Robust.Transition 2 m N := fun t i a =>
      if Robust.robustValue M (t.val + 1) 1 ≤ Robust.robustValue M (t.val + 1) 0 then
        ![pn t i a + δ t i a, 1 - (pn t i a + δ t i a)]
      else ![pn t i a - δ t i a, 1 - (pn t i a - δ t i a)]
    ∃ hP : ∀ t i a, P t i a ∈ M.rows t i a, Robust.WorstRows M ⟨P, hP⟩ := by sorry

end RobustOpt2009.RobustMDP.RobustDP
