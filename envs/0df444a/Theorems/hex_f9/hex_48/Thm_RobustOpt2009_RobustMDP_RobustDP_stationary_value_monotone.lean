-- Prove2me | Theorems.hex_f9.hex_48.Thm_RobustOpt2009_RobustMDP_RobustDP_stationary_value_monotone
-- name    : RobustOpt2009.RobustMDP.RobustDP.stationary_value_monotone
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:16:41.998943+00:00
-- url     : https://prove2.me/theorems/f948bb31-f56d-505f-af49-f7a90b485920
-- title:
--   Time-monotonicity of the robust value function for time-invariant models
-- statement:
--   Monotonicity in time of the robust value function for time-invariant models: if the terminal cost is a supersolution (respectively subsolution) of one step of the robust Bellman recursion, then the optimal robust cost-to-go is nondecreasing (respectively nonincreasing) in time.
--
--   Let $M$ be a finite-horizon robust Markov decision model with $n$ states, $m\ge1$ actions and horizon $N$. Assume $M$ is time-invariant: the stage costs $c_t(i,a)=c(i,a)$ and the uncertainty sets $\mathcal P_t(i,a)=\mathcal P(i,a)$ do not depend on $t<N$. Write
--   $$
--   (Tv)(i)=\min_a\Big[c(i,a)+\sup_{p\in\mathcal P(i,a)}\sum_jp(j)v(j)\Big]
--   $$
--   for the robust Bellman operator, and let $v^*$ be the robust value function from (13.3.1), with $v^*_t=c_N$ for $t\ge N$ and $v^*_t=Tv^*_{t+1}$ for $t<N$.
--
--   1. If $Tc_N\le c_N$, then $v^*_t\le v^*_{t+1}$ for all $t$.
--   2. If $c_N\le Tc_N$, then $v^*_{t+1}\le v^*_t$ for all $t$.
--
--   In a time-invariant problem, $v^*_t$ is the optimal worst-case cost with $N-t$ periods remaining. The statement says that when one extra period helps (respectively hurts) at the terminal cost, it helps (respectively hurts) at every horizon. For example, in problems with an absorbing zero-cost destination, a terminal penalty that cannot be improved by one more move makes longer horizons never worse.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Theorem 13.3.1: robust backward recursion (13.3.1), pp. 349-350. https://doi.org/10.1515/9781400831050

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust

namespace RobustOpt2009.RobustMDP.RobustDP

theorem stationary_value_monotone {n m N : ℕ} [Nonempty (Fin m)] (M : Robust.Model n m N)
    (hc : ∀ t s : Fin N, M.cost t = M.cost s) (hr : ∀ t s : Fin N, M.rows t = M.rows s) :
    ((∀ (t : Fin N) (i : Fin n),
        (⨅ a : Fin m, Robust.actionValue M t i a M.terminal) ≤ M.terminal i) →
      ∀ (t : ℕ) (i : Fin n), Robust.robustValue M t i ≤ Robust.robustValue M (t + 1) i) ∧
    ((∀ (t : Fin N) (i : Fin n),
        M.terminal i ≤ ⨅ a : Fin m, Robust.actionValue M t i a M.terminal) →
      ∀ (t : ℕ) (i : Fin n), Robust.robustValue M (t + 1) i ≤ Robust.robustValue M t i) := by
  sorry

end RobustOpt2009.RobustMDP.RobustDP
