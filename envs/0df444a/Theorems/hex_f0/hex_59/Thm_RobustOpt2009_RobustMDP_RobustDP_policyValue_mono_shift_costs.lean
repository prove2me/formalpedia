-- Prove2me | Theorems.hex_f0.hex_59.Thm_RobustOpt2009_RobustMDP_RobustDP_policyValue_mono_shift_costs
-- name    : RobustOpt2009.RobustMDP.RobustDP.policyValue_mono_shift_costs
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T02:44:00.0966+00:00
-- url     : https://prove2.me/theorems/f059976a-2884-5474-ae79-610a013e57ad
-- title:
--   Worst-case strategy values: monotone in costs, $v'^u_t=v^u_t+\kappa$ under terminal shift
-- statement:
--   The worst-case value of a fixed strategy is monotone in the cost data and translation-equivariant in the terminal cost.
--
--   Let $\mathcal M$ and $\mathcal M'$ be two finite-horizon robust Markov decision models with $n$ states, $m$ actions and horizon $N$. They have the same uncertainty sets $\mathcal P_t(i,a)$ (nonempty, closed, inside the probability simplex). Fix a control strategy $u$, and let $v^u_t$ and $v'^u_t$ be its worst-case value functions in the two models, given by the recursion (13.3.4).
--
--   1. **Monotonicity.** If $c_t(i,a)\le c'_t(i,a)$ for all $t<N$, $i$, $a$, and $c_N\le c'_N$, then $v^u_t\le v'^u_t$ componentwise for every stage $t$.
--   2. **Translation.** If the stage costs coincide and $c'_N=c_N+\kappa$ for a constant $\kappa$, then for every stage $t$ and state $i$,
--   $$
--   v'^u_t(i)=v^u_t(i)+\kappa .
--   $$
--
--   These properties hold because transition rows are probability vectors: $\max_p p^\top(w+\kappa\mathbf 1)=\max_p p^\top w+\kappa$, and the maximum is monotone in $w$. They are the fixed-strategy counterparts of the corresponding properties of the optimal recursion (13.3.1).
--
--   **Formalization Note.** The recursion (13.3.4) is `Robust.policyValue`. Equality of stage costs is equality of functions.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Theorem 13.3.1, worst-case value recursion (13.3.4) initialized with v_N = c_N, p. 350. https://doi.org/10.1515/9781400831050

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust

namespace RobustOpt2009.RobustMDP.RobustDP

theorem policyValue_mono_shift_costs {n m N : ℕ} (M M' : Robust.Model n m N)
    (hrows : M'.rows = M.rows) (u : Robust.Control n m N) :
    ((∀ t i a, M.cost t i a ≤ M'.cost t i a) → (∀ i, M.terminal i ≤ M'.terminal i) →
      ∀ t : ℕ, Robust.policyValue M u t ≤ Robust.policyValue M' u t) ∧
    (∀ κ : ℝ, M'.cost = M.cost → (∀ i, M'.terminal i = M.terminal i + κ) →
      ∀ (t : ℕ) (i : Fin n), Robust.policyValue M' u t i = Robust.policyValue M u t i + κ) := by sorry

end RobustOpt2009.RobustMDP.RobustDP
