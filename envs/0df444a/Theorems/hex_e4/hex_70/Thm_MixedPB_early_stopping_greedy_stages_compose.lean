-- Prove2me | Theorems.hex_e4.hex_70.Thm_MixedPB_early_stopping_greedy_stages_compose
-- name    : MixedPB.early_stopping_greedy_stages_compose
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:52:13.072106+00:00
-- url     : https://prove2.me/theorems/e470ec98-f2f2-5e54-91b2-cd7980a5837e
-- title:
--   Early-stopping Greedy stages compose
-- statement:
--   A sequence of early-stopping Greedy stages with non-decreasing budgets acts as a single early-stopping Greedy stage with the last budget.
--
--   Let $I$ be a participatory budgeting instance and let $R_1, \dots, R_m, G$ be voting rules that implement Greedy with early stopping on $I$. That is, for every rule budget $B'$ and every input set $S$, each returns a possible outcome of early-stopping Greedy started at $S$ with budget $B'$. Run the mixed rule $[R_1, \dots, R_m, G]$ from a pre-selected set $P_0$ with rule budgets
--   $$
--   B_1 \le B_2 \le \dots \le B_m \le B .
--   $$
--   Then the final outcome $P^*$ is a possible outcome of a single run of early-stopping Greedy from $P_0$ with budget $B$:
--   $$
--   P^* \in \mathrm{Greedy}^{\mathrm{ES}}(B, P_0).
--   $$
--
--   This is the multi-stage form of `MixedPB.early_stopping_greedy_split_is_early_stopping_greedy`. Proportionality guarantees proved for a single early-stopping Greedy stage before MES therefore transfer to any chain of such stages; see `MixedPB.theorem_3_multi_stage_greedy_equal_split_ejr_plus_two`.
--
--   **Formalization Note** The mixed execution is the platform's `MixedRun` relation over rule and budget lists; the schedule hypothesis is `(bs ++ [B]).Pairwise (· ≤ ·)`.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Appendix 'Effects of Splitting the Budget', paragraph 'Mixing Greedy with Itself'; Greedy with early stopping (Section 3); mixed rules (Definition 2)

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_23.hex_77.Def_MixedPB_MixedRule

set_option autoImplicit false

namespace MixedPB

theorem early_stopping_greedy_stages_compose {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (Rs : List (VotingRule n P))
    (hR : ∀ R ∈ Rs, ∀ B S, IsGreedyOutcome I .earlyStopping B S (R I B S))
    (G : VotingRule n P) (hG : ∀ B S, IsGreedyOutcome I .earlyStopping B S (G I B S))
    (bs : List ℝ) (B : ℝ) (hsched : (bs ++ [B]).Pairwise (· ≤ ·))
    (P₀ Pstar : Finset P) (h : MixedRun I (Rs ++ [G]) (bs ++ [B]) P₀ Pstar) :
    IsGreedyOutcome I .earlyStopping B P₀ Pstar := by sorry

end MixedPB
