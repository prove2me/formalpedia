-- Prove2me | Theorems.hex_f1.hex_53.Thm_MixedPB_greedy_cc_multiwinner_jr
-- name    : MixedPB.greedy_cc_multiwinner_jr
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:31:05.00327+00:00
-- url     : https://prove2.me/theorems/f1531b94-9c54-5adb-a1f3-69335246bdd5
-- title:
--   GreedyCC satisfies JR in multiwinner instances
-- statement:
--   In multiwinner instances, GreedyCC satisfies justified representation (JR) in its classical form.
--
--   Let $I$ be an approval-based instance with $n$ voters in which every project has cost $1$ (the multiwinner setting of Section 7.1, with committee size $k=B$). Let $Q$ be any outcome of GreedyCC run with budget $B$ and no pre-selected projects. Let $N'\subseteq N$ be a group of voters with
--
--   $$
--   |N'| \ge \frac{n}{B},
--   $$
--
--   and suppose the members of $N'$ approve a common project. Then some voter $i\in N'$ is represented, i.e. $A_i\cap Q\neq\emptyset$.
--
--   This is the classical justified-representation property of greedy Chamberlin–Courant in committee elections (Aziz et al., 2017). Here it follows from the [participatory-budgeting form of JR up to any project](p2m:theorem/48d51b7c-8a29-5475-809f-f37d6de36bee).
--
--   **Formalization Note** The group-size condition is stated as $n\le|N'|\cdot B$, and the common project is given by nonemptiness of `commonApproved I N'`.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Section 7.1 (Multiwinner Voting: unit costs) and Appendix E (GreedyCC); classical JR of greedy CC (Aziz, Brill, Conitzer, Elkind, Freeman, Walsh 2017, Justified Representation in Approval-Based Committee Voting)

import Theorems.hex_48.hex_d5.Thm_MixedPB_greedy_cc_jr_up_to_any_project
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem greedy_cc_multiwinner_jr {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (hc : ∀ p, I.cost p = 1) (Q : Finset P)
    (hQ : IsGreedyCCOutcome I I.budget ∅ Q) (N' : Finset (Fin n))
    (hN : (n : ℝ) ≤ N'.card * I.budget) (hcommon : (commonApproved I N').Nonempty) :
    ∃ i ∈ N', (I.approvals i ∩ Q).Nonempty := by sorry

end MixedPB
