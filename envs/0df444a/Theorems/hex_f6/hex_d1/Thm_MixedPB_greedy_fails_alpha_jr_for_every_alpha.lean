-- Prove2me | Theorems.hex_f6.hex_d1.Thm_MixedPB_greedy_fails_alpha_jr_for_every_alpha
-- name    : MixedPB.greedy_fails_alpha_jr_for_every_alpha
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:07:34.416948+00:00
-- url     : https://prove2.me/theorems/f6d112e2-3029-59d8-84a5-911d69b7c828
-- title:
--   Greedy fails $\alpha$-JR for every $\alpha>0$
-- statement:
--   Greedy, the utilitarian rule that selects projects by maximum support, does not satisfy justified representation up to any project, even approximately.
--
--   For every $\alpha>0$ there is an approval-based participatory budgeting instance $I$ (voters $N$, $|N|=n$, approval sets $A_i$, costs $c$, budget $B$) with the following properties:
--
--   1. Standard Greedy with budget $B$, run from the empty set, has an outcome.
--   2. *Every* such outcome $Q$ violates $\alpha$-JR up to any project. That is, there are a nonempty group $N'$ of voters all unrepresented in $Q$ ($A_i\cap Q=\emptyset$ for $i\in N'$) and a project $p\notin Q$ approved by all of $N'$ with
--   $$
--   c(p)\;\le\;\frac{\alpha\,|N'|\,B}{n}.
--   $$
--
--   A witness has a minority of $g=\lceil1/\alpha\rceil$ voters with a common unit-cost project. Greedy spends the whole budget on the majority's more popular projects and never reaches the minority's project.
--
--   This strengthens the failure of $\alpha$-EJR+ for Greedy: even the weakest proportionality notion fails. It is why the paper mixes Greedy with a proportional rule.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Section 2 (Greedy rule) and the discussion motivating mixed rules (Greedy is not proportional); JR in the PB sense

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem greedy_fails_alpha_jr_for_every_alpha (α : ℝ) (hα : 0 < α) :
    ∃ (n m : ℕ) (I : Instance n (Fin m)),
      (∃ Q, IsGreedyOutcome I .standard I.budget ∅ Q) ∧
      ∀ Q, IsGreedyOutcome I .standard I.budget ∅ Q →
        ∃ N' : Finset (Fin n), N'.Nonempty ∧ (∀ i ∈ N', I.approvals i ∩ Q = ∅) ∧
          ∃ p ∈ commonApproved I N' \ Q, I.cost p ≤ α * (N'.card : ℝ) * I.budget / (n : ℝ) := by sorry

end MixedPB
