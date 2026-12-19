-- Prove2me | Theorems.hex_dd.hex_7a.Thm_MixedPB_mes_satisfies_ejr1
-- name    : MixedPB.mes_satisfies_ejr1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:28:44.161472+00:00
-- url     : https://prove2.me/theorems/dd7a4bad-f4da-5917-bb86-52e6d50c502d
-- title:
--   MES satisfies EJR up to one project
-- statement:
--   The Method of Equal Shares satisfies EJR up to one project.
--
--   Let $I$ be a participatory-budgeting instance with cost satisfaction, budget $B$ and $n$ voters, and let $\alpha\ge0$. Let $P^*$ be the outcome of any terminal run of MES (any tie-breaking) started from no pre-selected projects, with every voter holding $\alpha B/n$. Then $P^*$ satisfies $\alpha$-budget EJR1 (Definition 14): for every $\alpha$-budget $T$-cohesive group $N'$, either $T\subseteq P^*$, or some $i\in N'$ and $p\in A_i\setminus P^*$ satisfy
--   $$
--   c(T)<c(A_i\cap P^*)+c(p).
--   $$
--
--   This is the paper's statement that "the outcome of $\mathrm{MES}(B_{MES},\emptyset)$ always satisfies EJR1". With $\alpha=1$ it is the classical EJR1 guarantee of MES.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), Appendix (EJR variants), after Definition 14: 'The outcome of MES(B_MES, emptyset) always satisfies EJR1'; arXiv 2606.23320v2

import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_8f.hex_36.Def_MixedPB_EJRVariants

set_option autoImplicit false

open MixedPB

namespace MixedPB

theorem mes_satisfies_ejr1 {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (α : ℝ) (hα : 0 ≤ α) (Pstar : Finset P)
    (h : IsCostMESOutcome I ∅ (fun _ => α * I.budget / n) Pstar) :
    EJR1 I α Pstar := by sorry

end MixedPB
