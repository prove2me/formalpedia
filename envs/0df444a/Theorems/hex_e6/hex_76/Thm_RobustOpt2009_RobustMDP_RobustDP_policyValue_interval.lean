-- Prove2me | Theorems.hex_e6.hex_76.Thm_RobustOpt2009_RobustMDP_RobustDP_policyValue_interval
-- name    : RobustOpt2009.RobustMDP.RobustDP.policyValue_interval
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T06:25:54.654131+00:00
-- url     : https://prove2.me/theorems/e6760325-c75b-5f09-b277-24caaf80da07
-- title:
--   Two-state interval uncertainty: explicit worst-case strategy evaluation (13.3.4)
-- statement:
--   For two-state models with interval uncertainty, the worst-case evaluation (13.3.4) of a fixed strategy has an explicit form.
--
--   Consider a finite-horizon robust Markov decision model with two states $\{0,1\}$, $m$ actions and horizon $N$. Its uncertainty sets are intervals around nominal transition probabilities:
--
--   $$
--   \mathcal P_t(i,a)=\{(p,1-p):|p-p^n_t(i,a)|\le\delta_t(i,a)\},\qquad 0\le\delta_t(i,a)\le\min\{p^n_t(i,a),\,1-p^n_t(i,a)\}.
--   $$
--
--   These are the sets of the weather model in the flight example. Fix a control strategy $u$, and let $v^u$ be its worst-case value function (13.3.4). Then for $t<N$, writing $a=u_t(i)$,
--
--   $$
--   v^u_t(i)=c_t(i,a)+p^n_t(i,a)\,v^u_{t+1}(0)+\big(1-p^n_t(i,a)\big)\,v^u_{t+1}(1)+\delta_t(i,a)\,\big|v^u_{t+1}(0)-v^u_{t+1}(1)\big| .
--   $$
--
--   So the effect of uncertainty on a given strategy, such as the nominal routing policy of the example, is computed by the nominal policy-evaluation step plus a robustness premium at every stage.
--
--   **Formalization Note.** The model is a `Robust.Model 2 m N` whose rows are the interval sets. The recursion (13.3.4) is `Robust.policyValue`.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Theorem 13.3.1, recursion (13.3.4), p. 350; Example 13.1.1 continued, pp. 352-353 (weather uncertainty box; nominal vs robust policy). https://doi.org/10.1515/9781400831050

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust

namespace RobustOpt2009.RobustMDP.RobustDP

theorem policyValue_interval {m N : ℕ} (M : Robust.Model 2 m N) (u : Robust.Control 2 m N)
    (pn δ : Fin N → Fin 2 → Fin m → ℝ)
    (hδ0 : ∀ t i a, 0 ≤ δ t i a) (hδ1 : ∀ t i a, δ t i a ≤ pn t i a)
    (hδ2 : ∀ t i a, δ t i a ≤ 1 - pn t i a)
    (hrows : ∀ t i a, M.rows t i a = {p | |p 0 - pn t i a| ≤ δ t i a ∧ p 1 = 1 - p 0})
    (t : ℕ) (h : t < N) (i : Fin 2) :
    Robust.policyValue M u t i =
      M.cost ⟨t, h⟩ i (u ⟨t, h⟩ i) +
        (pn ⟨t, h⟩ i (u ⟨t, h⟩ i) * Robust.policyValue M u (t + 1) 0 +
          (1 - pn ⟨t, h⟩ i (u ⟨t, h⟩ i)) * Robust.policyValue M u (t + 1) 1 +
          δ ⟨t, h⟩ i (u ⟨t, h⟩ i) *
            |Robust.policyValue M u (t + 1) 0 - Robust.policyValue M u (t + 1) 1|) := by sorry

end RobustOpt2009.RobustMDP.RobustDP
