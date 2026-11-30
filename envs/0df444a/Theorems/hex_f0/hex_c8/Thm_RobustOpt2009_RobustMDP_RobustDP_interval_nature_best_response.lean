-- Prove2me | Theorems.hex_f0.hex_c8.Thm_RobustOpt2009_RobustMDP_RobustDP_interval_nature_best_response
-- name    : RobustOpt2009.RobustMDP.RobustDP.interval_nature_best_response
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:47:36.088861+00:00
-- url     : https://prove2.me/theorems/f0c81f81-ccd4-5abb-8ea2-5e33fd968c32
-- title:
--   Interval uncertainty: bang-bang best response of nature attains the worst-case cost (13.3.4)
-- statement:
--   For two-state interval uncertainty, nature's best response to any fixed control strategy is an explicit bang-bang policy, and it realizes the strategy's worst-case cost (13.3.4).
--
--   Consider a finite-horizon robust Markov decision model with two states $\{0,1\}$, $m$ actions and horizon $N$. Its uncertainty sets are
--
--   $$
--   \mathcal P_t(i,a)=\{(p,1-p):|p-p^n_t(i,a)|\le\delta_t(i,a)\},\qquad 0\le\delta_t(i,a)\le\min\{p^n_t(i,a),1-p^n_t(i,a)\}.
--   $$
--
--   Fix a control strategy $u$ with worst-case value function $v^u$ from (13.3.4). Define
--
--   $$
--   P^u_t(i,a)=\begin{cases}\big(p^n_t(i,a)+\delta_t(i,a),\,1-p^n_t(i,a)-\delta_t(i,a)\big), & v^u_{t+1}(0)\ge v^u_{t+1}(1),\\ \big(p^n_t(i,a)-\delta_t(i,a),\,1-p^n_t(i,a)+\delta_t(i,a)\big), & \text{otherwise}.\end{cases}
--   $$
--
--   Then $P^u$ is an admissible nature policy. For every stage $t$ and every initial weighting $q\ge0$:
--
--   1. the expected cost of $u$ against $P^u$ equals $\sum_i q_i\,v^u_t(i)$;
--   2. this cost is the maximum of $C_t(u,P;q)$ over all admissible nature policies $P$.
--
--   So the "effect of uncertainty on a given strategy", evaluated by (13.3.4), is attained by a concrete bang-bang weather policy. In the flight example, this is how nature degrades the nominal routing policy.
--
--   **Formalization Note.** $P^u$ is given inline by `let`. The cost $C_t$ is `Robust.costFrom` on the model's data.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Theorem 13.3.1, worst-case value recursion (13.3.4) ('the effect of uncertainty on a given strategy'), p. 350; Example 13.1.1 continued, pp. 352-353. https://doi.org/10.1515/9781400831050

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust

namespace RobustOpt2009.RobustMDP.RobustDP

theorem interval_nature_best_response {m N : ℕ} (M : Robust.Model 2 m N)
    (u : Robust.Control 2 m N) (pn δ : Fin N → Fin 2 → Fin m → ℝ)
    (hδ0 : ∀ t i a, 0 ≤ δ t i a) (hδ1 : ∀ t i a, δ t i a ≤ pn t i a)
    (hδ2 : ∀ t i a, δ t i a ≤ 1 - pn t i a)
    (hrows : ∀ t i a, M.rows t i a = {p | |p 0 - pn t i a| ≤ δ t i a ∧ p 1 = 1 - p 0}) :
    let P : Robust.Transition 2 m N := fun t i a =>
      if Robust.policyValue M u (t.val + 1) 1 ≤ Robust.policyValue M u (t.val + 1) 0 then
        ![pn t i a + δ t i a, 1 - (pn t i a + δ t i a)]
      else ![pn t i a - δ t i a, 1 - (pn t i a - δ t i a)]
    (∀ t i a, P t i a ∈ M.rows t i a) ∧
      ∀ (t : ℕ) (q : Fin 2 → ℝ), (∀ i, 0 ≤ q i) →
        Robust.costFrom M.toData u P t q = ∑ i, q i * Robust.policyValue M u t i ∧
        IsGreatest (Set.range fun P' : Robust.Nature M => Robust.costFrom M.toData u P'.val t q)
          (Robust.costFrom M.toData u P t q) := by sorry

end RobustOpt2009.RobustMDP.RobustDP
