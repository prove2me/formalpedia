-- Prove2me | Theorems.hex_ff.hex_17.Thm_CardinalMatching_contraction_certificate
-- name    : CardinalMatching.contraction_certificate
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-12T01:21:24.05693+00:00
-- url     : https://prove2.me/theorems/ff17ca89-fb08-5369-97fc-9f50eb4c62a4
-- title:
--   Bounded linear certificates for contracted EF+PO allocations
-- statement:
--   Let $x$ be any envy-free Pareto-optimal fractional perfect matching in an admissible modified instance with $n\ge4$ and step $\varepsilon\le1/(5n^5)$. Then $x$ has positive supporting weights and a nonnegative optimal dual as in Step 2, rescaled to maximum non-dummy budget one.
--
--   In addition, set $X=\widehat x$ and $W_i=\sum_j u_{ij}X_{ij}$. There exist real vectors $a,r$ satisfying
--   $$
--   \begin{aligned}
--   1/4\le a_i&\le5n^2, &0\le r_j&\le10n^2,\\
--   \sum_j r_j X_{ij}&\le1, &1+a_i(u_{ij}-W_i-6/n)&\le r_j
--   \end{aligned}
--   $$
--   for every original agent and good. This bounded linear system gives a way to recover approximate prices from contracted data alone.
--
--   **Formalization Note** The second conclusion is an auxiliary estimate derived for a weak-feasibility implementation of Theorem 8. It makes no algorithmic assumption about computing exact supporting weights.
-- source:
--   Tröbst and Vazirani, https://arxiv.org/pdf/2402.08851v6, §2.2, Steps 1–5 (pp. 8–14), Theorems 8 and 24 (p. 14, proofs). Auxiliary consequence of Lemma 6 (App. A) and the rescaled Step 2 inequalities, Lemmas 13–18 and 23.

import Mathlib
import Definitions.hex_5f.hex_5b.Def_CardinalMatching_ModParams_IsStep2Context
import Definitions.hex_56.hex_fe.Def_CardinalMatching_ModParams_xhat

namespace CardinalMatching

theorem contraction_certificate {n : ℕ} (P : ModParams n) (hn : 4 ≤ n) (had : P.Admissible)
    (hε : P.ε ≤ 1 / (5 * (n : ℝ) ^ 5)) (x : P.Agent → P.Good → ℝ)
    (hx : IsFracPerfectMatching x) (hef : IsEnvyFree P.util x) (hpo : IsParetoOptimal P.util x) :
    (∃ (α : P.Agent → ℝ) (p : P.Good → ℝ) (q : P.Agent → ℝ),
      P.IsStep2Context x α p q ∧ P.IsRescaled x α q) ∧
    ∃ a r : Fin n → ℝ, (∀ i, 1 / 4 ≤ a i ∧ a i ≤ 5 * (n : ℝ)^2) ∧
      (∀ j, 0 ≤ r j ∧ r j ≤ 10 * (n : ℝ)^2) ∧
      (∀ i, ∑ j, r j * P.xhat x i j ≤ 1) ∧
      ∀ i j, 1 + a i * (P.u i j - (∑ l, P.u i l * P.xhat x i l) - 6 / (n : ℝ)) ≤ r j := by sorry

end CardinalMatching
