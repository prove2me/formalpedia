-- Prove2me | Theorems.hex_ff.hex_42.Thm_MixedPB_mixing_early_stopping_greedy_with_greedy_is_greedy
-- name    : MixedPB.mixing_early_stopping_greedy_with_greedy_is_greedy
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:30:09.822618+00:00
-- url     : https://prove2.me/theorems/ff422c4d-ac90-5cd0-8a9e-3533c8d35ead
-- title:
--   Mixing early-stopping Greedy with Greedy equals Greedy
-- statement:
--   Mixing early-stopping Greedy with standard Greedy gives the same outcome as standard Greedy alone.
--
--   Let $I$ be a participatory budgeting instance and let $B_1 \le B_2$ be two budgets. Write $\mathrm{Greedy}(B, P_0)$ for the set of possible outcomes of standard Greedy started from the pre-selected set $P_0$ with budget limit $B$. It repeatedly adds an affordable unselected project with the largest number of supporters, breaking ties arbitrarily, and stops once no project is affordable. Write $\mathrm{Greedy}^{\mathrm{ES}}(B, P_0)$ for the possible outcomes of Greedy with early stopping. It repeatedly considers an unselected project with the largest number of supporters, adds it if it is affordable, and stops as soon as it is not.
--
--   For every pre-selected set $P_0$ and every set $P^*$ of projects,
--
--   $$
--   P^* \in \mathrm{Greedy}(B_2, P_0) \iff \exists\, T \in \mathrm{Greedy}^{\mathrm{ES}}(B_1, P_0) \text{ such that } P^* \in \mathrm{Greedy}(B_2, T).
--   $$
--
--   In words: the two-stage mixed rule $[\mathrm{Greedy}^{\mathrm{ES}}, \mathrm{Greedy}]$ with rule budgets $[B_1, B_2]$ produces exactly the outcomes of the non-mixed Greedy rule with budget $B_2$ (for every tie-breaking on one side there is a matching tie-breaking on the other).
--
--   The paper remarks that this identity nullifies the budget-splitting effects of mixing Greedy with itself. Those effects arise when the first component is the exhaustive standard Greedy.
--
--   **Formalization Note** Greedy runs are the relation `GreedyRun` with arbitrary tie-breaking, so both directions quantify over runs rather than a fixed deterministic rule. The hypothesis $B_1 \le B_2$ matches the mixed-rule framework, where rule budgets are non-decreasing.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Appendix H.4 'Effects of Splitting the Budget', paragraph 'Mixing Greedy with Itself' (remark: if the first Greedy uses early stopping, [Greedy, Greedy] is identical to Greedy); Greedy with early stopping as in Section 3

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy

set_option autoImplicit false

namespace MixedPB

theorem mixing_early_stopping_greedy_with_greedy_is_greedy {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (B₁ B₂ : ℝ) (hB : B₁ ≤ B₂) (P₀ Pstar : Finset P) :
    IsGreedyOutcome I .standard B₂ P₀ Pstar ↔
      ∃ T, IsGreedyOutcome I .earlyStopping B₁ P₀ T ∧
        IsGreedyOutcome I .standard B₂ T Pstar := by sorry

end MixedPB
