-- Prove2me | Theorems.hex_ef.hex_f8.Thm_RobustOpt2009_RobustMDP_RobustDP_worstRows_isLeast
-- name    : RobustOpt2009.RobustMDP.RobustDP.worstRows_isLeast
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:16:28.367257+00:00
-- url     : https://prove2.me/theorems/eff821f6-8b13-4335-b47e-b1ab7eade37c
-- title:
--   Rows chosen by (13.3.3) form a worst-case nature policy
-- statement:
--   In the finite-horizon robust model with a nonempty finite action set, let $v$ be the robust recursion (13.3.1). Let $p$ be an admissible nature policy chosen by rule (13.3.3), so that every row maximizes the next-stage value:
--   $$\sum_j p^a_{ti}(j)\,v_{t+1}(j)=\max_{p'\in P^a_{ti}}\sum_j p'(j)\,v_{t+1}(j)\qquad\text{for all }t<N,\ i,\ a.$$
--   Then, for every stage $t$ and every nonnegative vector $q$, the best expected cost a controller can achieve against $p$ is attained and equals
--   $$\min_u C_t(u,p;q)=\sum_i q(i)\,v_t(i).$$
--
--   This is the sense in which (13.3.3) defines a worst-case nature policy: committing to these rows, nature forces every control to pay at least the robust value $q^Tv_t$, and greedy controls pay exactly that. Combined with the min–max statement of Theorem 13.3.1, it shows that the saddle value $q_0^Tv_0$ is attained by the pair (greedy control, worst rows).
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Theorem 13.3.1, rule (13.3.3) ('the corresponding worst-case nature policy'), p. 350. https://doi.org/10.1515/9781400831050

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust

namespace RobustOpt2009.RobustMDP.RobustDP

theorem worstRows_isLeast {n m N : ℕ} [Nonempty (Fin m)] (M : Robust.Model n m N)
    (P : Robust.Nature M) (hP : Robust.WorstRows M P) (t : ℕ) (q : Fin n → ℝ)
    (hq : ∀ i, 0 ≤ q i) :
    IsLeast (Set.range fun u : Robust.Control n m N => Robust.costFrom M.toData u P.val t q)
      (∑ i, q i * Robust.robustValue M t i) := by sorry

end RobustOpt2009.RobustMDP.RobustDP
