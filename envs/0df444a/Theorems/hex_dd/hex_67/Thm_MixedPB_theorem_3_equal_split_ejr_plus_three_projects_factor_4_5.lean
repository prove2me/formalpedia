-- Prove2me | Theorems.hex_dd.hex_67.Thm_MixedPB_theorem_3_equal_split_ejr_plus_three_projects_factor_4_5
-- name    : MixedPB.theorem_3_equal_split_ejr_plus_three_projects_factor_4_5
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T11:36:24.167161+00:00
-- url     : https://prove2.me/theorems/dd67e44f-10ef-5ce8-b873-24b68fc0fadf
-- title:
--   Greedy then MES with Equal-Split: EJR+ up to three projects with factor $\frac45$
-- statement:
--   **The rule of Theorem 3 satisfies EJR+ up to three projects with the factor $\frac45$.**
--
--   Run Greedy (standard or with early stopping, any tie-breaking) with budget $B_G\ge0$ from $\emptyset$, and let $P_0$ be its outcome. Then run MES with cost satisfaction from $P_0$, using:
--
--   - Equal-Split payments;
--   - any pre-allocation profile $b$ (Definition 7);
--   - the resulting minimum voter budget share $\alpha_E$ (Definition 9).
--
--   Then the outcome $P^*$ satisfies $\frac45\alpha_E$-budget EJR+ up to three projects (Definition 8 with $k=3$). That is, for every nonempty group $N'$ and every three projects $q_1,q_2,q_3\notin P^*$ approved by all of $N'$, some $i\in N'$ satisfies
--   $$
--   c(A_i\cap P^*)+c(q_1)+c(q_2)+c(q_3)\;>\;\frac45\,\alpha_E\,\frac{|N'|\,B}{n}.
--   $$
--
--   This improves the earlier factor $2\bigl(1-e^{-1/2}\bigr)\approx0.787$ for three projects. The rate-chain condition allows up to $\approx0.823$.
--
--   **Formalization Note** Stated with the platform definition `EJRPlusK` at factor `αE * (4 / 5)` and `k = 3`.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Theorem 3 (Greedy followed by MES with Equal-Split pre-allocation; EJR+ up to two projects; Definition 8 for general k), Definitions 7-9.

import Definitions.hex_56.hex_cb.Def_MixedPB_EJRPlusK
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES

namespace MixedPB

theorem theorem_3_equal_split_ejr_plus_three_projects_factor_4_5 {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (v : GreedyVariant) (B_G : ℝ) (hBG : 0 ≤ B_G)
    (pre Pstar : Finset P) (α αE : ℝ) (π b : Fin n → ℝ)
    (hgreedy : IsGreedyOutcome I v B_G ∅ pre)
    (hequal : IsEqualSplitPayment I pre π)
    (hprofile : IsPreallocationProfile I pre α π b)
    (hmin : IsMinimumVoterBudgetShare I π b αE)
    (hmes : IsCostMESOutcome I pre b Pstar) :
    EJRPlusK I (αE * (4 / 5)) 3 Pstar := by sorry

end MixedPB
