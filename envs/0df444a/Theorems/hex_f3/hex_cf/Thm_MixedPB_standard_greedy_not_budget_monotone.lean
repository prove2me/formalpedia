-- Prove2me | Theorems.hex_f3.hex_cf.Thm_MixedPB_standard_greedy_not_budget_monotone
-- name    : MixedPB.standard_greedy_not_budget_monotone
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:04:13.07636+00:00
-- url     : https://prove2.me/theorems/f3cf60e4-8105-55e4-9da1-6b15d39f37ec
-- title:
--   Standard Greedy is not budget-monotone
-- statement:
--   Standard Greedy is not monotone in the budget.
--
--   There exist a participatory budgeting instance $I$, budgets $B_1 \le B_2$, and an outcome $T$ of standard Greedy from $\emptyset$ with budget $B_1$ such that no outcome $U$ of standard Greedy from $\emptyset$ with budget $B_2$ contains $T$:
--   $$
--   T \not\subseteq U \quad \text{for every } U \in \mathrm{Greedy}(B_2, \emptyset).
--   $$
--
--   In the witness, $B_1 = 5$ and $B_2 = 10$. Project $a$ costs $6$ and has two supporters, and project $b$ costs $5$ and has one supporter. With budget $5$, Greedy must select $b$. With budget $10$, it must select $a$, after which $b$ no longer fits.
--
--   Contrast with `MixedPB.early_stopping_greedy_budget_monotone`. This non-monotonicity is the mechanism behind the budget-splitting effects discussed in the paper's appendix ("Effects of Splitting the Budget"). The first exhaustive Greedy stage commits to projects that Greedy with the full budget would not choose.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Greedy (Section 2, PDF p. 3); Appendix 'Effects of Splitting the Budget', paragraph 'Splitting the Budget Between Exhaustive Rules'

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy

set_option autoImplicit false

namespace MixedPB

theorem standard_greedy_not_budget_monotone : ∃ (n : ℕ) (I : Instance n (Fin 2)) (B₁ B₂ : ℝ) (T : Finset (Fin 2)),
    B₁ ≤ B₂ ∧ IsGreedyOutcome I .standard B₁ ∅ T ∧
      ∀ U, IsGreedyOutcome I .standard B₂ ∅ U → ¬ T ⊆ U := by sorry

end MixedPB
