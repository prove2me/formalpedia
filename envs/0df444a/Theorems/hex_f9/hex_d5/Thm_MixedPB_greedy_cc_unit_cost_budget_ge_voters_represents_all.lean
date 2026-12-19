-- Prove2me | Theorems.hex_f9.hex_d5.Thm_MixedPB_greedy_cc_unit_cost_budget_ge_voters_represents_all
-- name    : MixedPB.greedy_cc_unit_cost_budget_ge_voters_represents_all
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:58:06.415086+00:00
-- url     : https://prove2.me/theorems/f9d58b3a-0234-5774-969e-e5ec951cc373
-- title:
--   With unit costs and budget at least n, Greedy-CC represents every voter
-- statement:
--   Let $I$ be a participatory-budgeting instance with $n$ voters and **unit costs** ($c(p)=1$ for every project), in which every voter approves at least one project ($A_i\neq\emptyset$ for all $i$). If the rule budget is at least the number of voters, $B'\ge n$, then every outcome $T$ of **Greedy Chamberlin–Courant** (Greedy-CC) with budget $B'$, started from the empty set, represents every voter:
--   $$A_i\cap T\neq\emptyset\qquad\text{for all } i\in N .$$
--
--   So in the unit-cost setting with budget $B'\ge n$, Greedy-CC attains the maximal fraction of represented voters, $1$ (Definition 16 of the source). This is in contrast with standard Greedy, which can leave nearly half of the voters unrepresented in multiwinner instances, and with MES and BOS, which can leave voters out even when a full cover is affordable.
--
--   **Formalization Note** Greedy-CC is the run relation `GreedyCCRun` (Appendix E). The bound $B'\ge n$ is stated over the reals. All tie-breakings are covered.
--
--   **Relation to JR.** When the rule budget equals the instance budget, this also follows from [JR up to any project for Greedy-CC](p2m:theorem/48d51b7c-8a29-5475-809f-f37d6de36bee), applied to single voters with $c(q)=1\le B/n$. The statement here allows any rule budget $B'\ge n$.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Appendix E (Greedy Chamberlin-Courant) and Definition 16 (fraction of represented voters).

import Definitions.hex_48.hex_1c.Def_MixedPB_GreedyCC
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem greedy_cc_unit_cost_budget_ge_voters_represents_all {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (hu : ∀ p, I.cost p = 1) (happ : ∀ i, (I.approvals i).Nonempty)
    (B : ℝ) (hB : (n : ℝ) ≤ B) (T : Finset P) (hT : GreedyCCRun I B ∅ T) :
    ∀ i, (I.approvals i ∩ T).Nonempty := by sorry

end MixedPB
