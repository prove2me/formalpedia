-- Prove2me | Theorems.hex_fd.hex_86.Thm_MixedPB_seq_phragmen_first_step_from_zero_loads
-- name    : MixedPB.seq_phragmen_first_step_from_zero_loads
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T01:31:54.510481+00:00
-- url     : https://prove2.me/theorems/fd86cf64-f32b-514f-9db0-6dd146757cfe
-- title:
--   Sequential Phragmén from zero loads first buys the cheapest project per supporter
-- statement:
--   The first step of [adapted Sequential Phragmén](p2m:definition/c9f7f970-47a6-54fd-8a96-13385d8ca219) from zero loads, as in the standard setting without pre-selected projects or with the Null pre-allocation (Appendix E).
--
--   Suppose all loads are $0$. Let $S$ be the selected set and $B$ the budget. Let $p$ be bought at time $t$, i.e. $\sum_{i\in N_p}\max(0,t)=c(p)$, with $t$ minimal: no project $q$ that fits into the remaining budget is fully earned at any earlier time. Then:
--
--   1. the purchase time is the cost of $p$ per supporter:
--   $$
--   t=\frac{c(p)}{|N_p|};
--   $$
--   2. $p$ minimizes cost per supporter among all projects that fit into the remaining budget:
--   $$
--   \frac{c(p)}{|N_p|}\le\frac{c(q)}{|N_q|}\quad\text{for every } q\notin S \text{ with } c(S)+c(q)\le B.
--   $$
--
--   So from zero loads, adapted Sequential Phragmén first selects an affordable project with the smallest cost per supporter.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Appendix E, paragraph 'Sequential Phragmén' (initial b_i = 0 and l_i = 0; minimum t with sum_{i in N_p} b_i - l_i = c(p))

import Definitions.hex_c9.hex_f7.Def_MixedPB_SeqPhragmen

open MixedPB

namespace MixedPB

theorem seq_phragmen_first_step_from_zero_loads {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (B : ℝ) (S : Finset P) (p : P) (t : ℝ)
    (ht : phragmenEarned I (fun _ => 0) p t = I.cost p)
    (hmin : ∀ q, AffordableAt I B S q → ∀ s < t, phragmenEarned I (fun _ => 0) q s < I.cost q) :
    t = I.cost p / (supporters I p).card ∧
    ∀ q, AffordableAt I B S q → I.cost p / (supporters I p).card ≤ I.cost q / (supporters I q).card := by sorry

end MixedPB
