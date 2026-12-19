-- Prove2me | Theorems.hex_e7.hex_7f.Thm_MixedPB_greedy_cc_unrepresented_step_iff_value_greedy_step
-- name    : MixedPB.greedy_cc_unrepresented_step_iff_value_greedy_step
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:15:43.879813+00:00
-- url     : https://prove2.me/theorems/e77fae07-86a7-5c5e-95bc-3cbdc555c139
-- title:
--   Before anyone is represented, Greedy-CC steps are Value-Greedy steps
-- statement:
--   While no voter is represented yet, Greedy Chamberlin–Courant behaves exactly like Value-Greedy for approval satisfaction.
--
--   Let $I$ be an instance, $B$ a budget, and $S$ a set of selected projects such that no voter approves any project in $S$; for instance $S=\emptyset$. Then:
--   1. For every project $q$, the Greedy-CC score of $q$ (its unrepresented supporters per unit of cost) equals its approval value for money:
--   $$
--   \mathrm{score}_S(q)=\frac{|\{i\in N_q : A_i\cap S=\emptyset\}|}{c(q)}=\frac{|N_q|}{c(q)}=v(q).
--   $$
--   2. Consequently, an affordable project $p$ maximizes the Greedy-CC score among the affordable projects if and only if it maximizes $v$ among them. So Greedy-CC can select $p$ next exactly when Value-Greedy with $\mu\equiv1$ can.
--
--   Together with the corresponding fact for Sequential Phragmén from zero loads, this shows that Greedy-CC, Sequential Phragmén, and Value-Greedy for approval satisfaction all make the same first choice from the empty outcome. The rules differ only in how they reweight voters after the first purchase.
--
--   **Formalization Note** The hypothesis is `∀ i, I.approvals i ∩ S = ∅`, and $v$ is `projectValue I (fun _ => 1)`.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Appendix E (Greedy Chamberlin-Courant) and Section 7.2 (Greedy by value for money).

import Definitions.hex_48.hex_1c.Def_MixedPB_GreedyCC
import Definitions.hex_8c.hex_d6.Def_MixedPB_ValueGreedy
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem greedy_cc_unrepresented_step_iff_value_greedy_step {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (B : ℝ) (S : Finset P) (hS : ∀ i, I.approvals i ∩ S = ∅) :
    (∀ q, greedyCCScore I S q = projectValue I (fun _ => 1) q) ∧
    ∀ p, (AffordableAt I B S p ∧
        ∀ q, AffordableAt I B S q → greedyCCScore I S q ≤ greedyCCScore I S p) ↔
      (AffordableAt I B S p ∧
        ∀ q, AffordableAt I B S q → projectValue I (fun _ => 1) q ≤ projectValue I (fun _ => 1) p) := by sorry

end MixedPB
