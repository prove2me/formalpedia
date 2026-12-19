-- Prove2me | Theorems.hex_f4.hex_61.Thm_MixedPB_mes_satisfies_strong_ejr_plus
-- name    : MixedPB.mes_satisfies_strong_ejr_plus
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T15:01:51.198519+00:00
-- url     : https://prove2.me/theorems/f461d27c-02d7-59eb-b68d-884b8fc0d7ba
-- title:
--   MES satisfies Strong EJR+ up to any project (Skowron)
-- statement:
--   **MES satisfies Strong EJR+ up to any project.**
--
--   Fix a PB instance with voters $N=\{1,\dots,n\}$, budget $B>0$, project costs $c(q)>0$, approval sets $A_i$, and supporter sets $N_q$, together with a positive additive satisfaction function $\mu(q)>0$ (Section 7.2). Let $\alpha\ge0$. Run the Method of Equal Shares with satisfaction $\mu$ from the empty set, giving every voter the budget $\alpha B/n$, until termination (with arbitrary tie-breaking), and let $P^*$ be the outcome.
--
--   Then $P^*$ satisfies $\alpha$-budget Strong EJR+ up to any project (Definition 11). For every $p\notin P^*$ and every voter group $N'$ with $N'\cap N_p\neq\emptyset$, some voter $i\in N'$ has
--
--   $$
--   \sum_{q\in(P^*\cup\{p\})\cap A_i}\mu(q)\min\left\{\frac{c(q)}{|N'\cap N_q|\,\mu(q)},\ \frac{c(p)}{|N'\cap N_p|\,\mu(p)}\right\}\ >\ \alpha\frac{B}{n}.
--   $$
--
--   This is the result of Skowron [2026] quoted after Definition 11 ("the outcome of MES always satisfies Strong EJR+ up to any project"). The paper builds on it in Theorem 5. With $\alpha=1$ it is the unparameterized statement.
--
--   **Formalization Note** Uses `GeneralSatisfaction`, `StrongEJRPlus`, `strongEJRTerm`, and `IsMESOutcome` from the platform definitions. The proof is a direct corollary of [mes_strong_ejr_plus_core](p2m:theorem/ced6b50f-0776-5ca6-a615-d91e06dff7cb).
-- source:
--   arXiv:2606.23320v2, Section 7.2, remark after Definition 11 (the outcome of MES always satisfies Strong EJR+ up to any project [Skowron, 2026])

import Definitions.hex_c9.hex_60.Def_MixedPB_GeneralSatisfaction

set_option autoImplicit false

namespace MixedPB

/-- MES satisfies Strong EJR+ up to any project (Skowron, quoted in Section 7.2): for any positive
satisfaction function, every terminal outcome of MES run from scratch with equal budgets
`α B / n` (`α ≥ 0`) satisfies `α`-budget Strong EJR+ up to any project (Definition 11). -/
theorem mes_satisfies_strong_ejr_plus {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (G : GeneralSatisfaction I) (α : ℝ) (hα : 0 ≤ α) (Pstar : Finset P)
    (h : IsMESOutcome I G.μ ∅ (fun _ => α * I.budget / n) Pstar) :
    StrongEJRPlus I G α Pstar := by sorry

end MixedPB
