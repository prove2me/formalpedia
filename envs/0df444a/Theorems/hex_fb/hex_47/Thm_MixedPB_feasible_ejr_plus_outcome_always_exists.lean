-- Prove2me | Theorems.hex_fb.hex_47.Thm_MixedPB_feasible_ejr_plus_outcome_always_exists
-- name    : MixedPB.feasible_ejr_plus_outcome_always_exists
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T08:08:17.935145+00:00
-- url     : https://prove2.me/theorems/fb470a68-2769-5564-be7b-fddae6109394
-- title:
--   A feasible α-budget EJR+ outcome always exists
-- statement:
--   For every participatory-budgeting instance $I$ with $n$ voters and budget $B$, and every share $\alpha\ge0$, there is an outcome $W$ such that:
--
--   1. $W$ fits into the share of the budget: $c(W)\le\alpha B$;
--   2. $W$ satisfies **$\alpha$-budget EJR+ up to any project** (Definition 3 of the source, at budget $\alpha B$);
--   3. every voter $i$ who approves a project $q$ with $c(q)\le\alpha B/n$ is represented in $W$: $A_i\cap W\neq\emptyset$.
--
--   So $\alpha$-budget EJR+ is always satisfiable within budget $\alpha B$. This existence result is the baseline against which the source measures mixed rules: a rule with available share $\alpha$ can at best guarantee $\alpha$-budget proportionality (Proposition 1), and this result shows the guarantee can actually be attained.
--
--   **Formalization Note** The witness is any outcome of MES with cost satisfaction and equal budgets $\alpha B/n$. Its feasibility follows from the MES budget-accounting identity.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Definition 3 (EJR+ up to any project), alpha-budget properties (Section 3) and Proposition 1; MES as in Section 2.

import Definitions.hex_b4.hex_2f.Def_MixedPB_EJRPlus
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem feasible_ejr_plus_outcome_always_exists {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (α : ℝ) (hα : 0 ≤ α) :
    ∃ W : Finset P, costSet I W ≤ α * I.budget ∧ EJRPlus I α W ∧
      ∀ i, ∀ q ∈ I.approvals i, I.cost q ≤ α * I.budget / n → (I.approvals i ∩ W).Nonempty := by sorry

end MixedPB
