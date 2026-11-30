-- Prove2me | Theorems.hex_f7.hex_91.Thm_RobustOpt2009_RobustMDP_RobustDP_approx_greedy_suboptimality
-- name    : RobustOpt2009.RobustMDP.RobustDP.approx_greedy_suboptimality
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T17:26:58.32216+00:00
-- url     : https://prove2.me/theorems/f79157d8-3903-5fd2-9c0c-7de065aacaef
-- title:
--   ε-greedy strategies are (N−t)ε-optimal in the worst case
-- statement:
--   A control strategy that selects actions only $\varepsilon$-approximately in the minimization (13.3.2) loses at most $\varepsilon$ per remaining stage in worst-case cost.
--
--   Consider a finite-horizon robust Markov decision model with $n$ states, $m\ge1$ actions and horizon $N$, robust value function $v^*$ from (13.3.1), and $Q_t(i,a;v)=c_t(i,a)+\sup_{p\in\mathcal P_t(i,a)}\sum_jp(j)v(j)$. Let $u$ be a strategy that is $\varepsilon$-greedy with respect to $v^*$:
--
--   $$
--   Q_t\big(i,u_t(i);v^*_{t+1}\big)\le Q_t\big(i,a;v^*_{t+1}\big)+\varepsilon\qquad\text{for all } t<N,\ i,\ a.
--   $$
--
--   Then its worst-case value function $v^u$ from (13.3.4) satisfies, for every stage $t$ and state $i$,
--
--   $$
--   v^*_t(i)\ \le\ v^u_t(i)\ \le\ v^*_t(i)+(N-t)^+\,\varepsilon .
--   $$
--
--   The optimal policy (13.3.2) requires exact minimization over actions, and therefore exact values of the inner maxima. When these are computed only approximately, the resulting strategy is still near-optimal for the robust counterpart (13.2.3), with a loss that grows at most linearly in the horizon.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Theorem 13.3.1: recursion (13.3.1), optimal policy rule (13.3.2), worst-case evaluation (13.3.4), pp. 349-350; Section 13.3.1 'Tractability Issues', p. 351. https://doi.org/10.1515/9781400831050

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust

namespace RobustOpt2009.RobustMDP.RobustDP

theorem approx_greedy_suboptimality {n m N : ℕ} [Nonempty (Fin m)] (M : Robust.Model n m N)
    (u : Robust.Control n m N) (ε : ℝ)
    (hu : ∀ (t : Fin N) (i : Fin n) (a : Fin m),
      Robust.actionValue M t i (u t i) (Robust.robustValue M (t.val + 1)) ≤
        Robust.actionValue M t i a (Robust.robustValue M (t.val + 1)) + ε) :
    ∀ (t : ℕ) (i : Fin n),
      Robust.robustValue M t i ≤ Robust.policyValue M u t i ∧
      Robust.policyValue M u t i ≤ Robust.robustValue M t i + ((N - t : ℕ) : ℝ) * ε := by sorry

end RobustOpt2009.RobustMDP.RobustDP
