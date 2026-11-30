-- Prove2me | Theorems.hex_ed.hex_7e.Thm_RobustOpt2009_RobustMDP_RobustDP_comparison_principle
-- name    : RobustOpt2009.RobustMDP.RobustDP.comparison_principle
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T17:40:28.362132+00:00
-- url     : https://prove2.me/theorems/ed7e7793-a0a2-5039-bf64-8b873aeef1af
-- title:
--   Comparison principle: sub/supersolutions of the robust Bellman recursion bound $v^*$
-- statement:
--   Comparison principle for the robust Bellman recursion: subsolutions of (13.3.1) lie below the robust value function, and supersolutions lie above it.
--
--   Consider a finite-horizon robust Markov decision model with $n$ states, $m$ actions, horizon $N$, terminal cost $c_N$, and stage operators
--   $$
--   Q_t(i,a;v)=c_t(i,a)+\sup_{p\in\mathcal P_t(i,a)}\sum_jp(j)v(j).
--   $$
--   Let $v^*$ be the robust value function from the backward recursion (13.3.1), with $v^*_t=c_N$ for $t\ge N$ and $v^*_t(i)=\min_a Q_t(i,a;v^*_{t+1})$ for $t<N$. Let $w=(w_t)_{t\in\mathbb N}$ be any family of vectors in $\mathbb R^n$.
--
--   1. **Subsolutions.** If $w_t\le c_N$ for $t\ge N$ and
--   $$
--   w_t(i)\le \min_a Q_t\big(i,a;w_{t+1}\big)\qquad\text{for all } t<N,\ i,
--   $$
--   then $w_t(i)\le v^*_t(i)$ for all $t$ and $i$.
--   2. **Supersolutions.** If $w_t\ge c_N$ for $t\ge N$ and
--   $$
--   \min_a Q_t\big(i,a;w_{t+1}\big)\le w_t(i)\qquad\text{for all } t<N,\ i,
--   $$
--   then $v^*_t(i)\le w_t(i)$ for all $t$ and $i$.
--
--   The robust value function is therefore the largest subsolution and the smallest supersolution of the recursion (13.3.1). Consequently, any family satisfying the inequalities certifies a lower or upper bound on the optimal worst-case cost of the robust counterpart (13.2.3), without solving the recursion exactly.
--
--   **Formalization Note** When there are no actions ($m=0$), the minimum over the empty action set is the Lean convention $0$; the statement holds in that case as well.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Theorem 13.3.1: robust backward recursion (13.3.1), pp. 349-350. https://doi.org/10.1515/9781400831050

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust

namespace RobustOpt2009.RobustMDP.RobustDP

theorem comparison_principle {n m N : ℕ} (M : Robust.Model n m N) (w : ℕ → Fin n → ℝ) :
    ((∀ t, N ≤ t → ∀ i, w t i ≤ M.terminal i) →
      (∀ (t : ℕ) (h : t < N) (i : Fin n),
        w t i ≤ ⨅ a : Fin m, Robust.actionValue M ⟨t, h⟩ i a (w (t + 1))) →
      ∀ (t : ℕ) (i : Fin n), w t i ≤ Robust.robustValue M t i) ∧
    ((∀ t, N ≤ t → ∀ i, M.terminal i ≤ w t i) →
      (∀ (t : ℕ) (h : t < N) (i : Fin n),
        (⨅ a : Fin m, Robust.actionValue M ⟨t, h⟩ i a (w (t + 1))) ≤ w t i) →
      ∀ (t : ℕ) (i : Fin n), Robust.robustValue M t i ≤ w t i) := by
  sorry

end RobustOpt2009.RobustMDP.RobustDP
