-- Prove2me | Theorems.hex_f7.hex_83.Thm_MixedPB_theorem_3_equal_split_half_ejr_plus_up_to_one_project
-- name    : MixedPB.theorem_3_equal_split_half_ejr_plus_up_to_one_project
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T11:13:36.987753+00:00
-- url     : https://prove2.me/theorems/f7832587-bbb3-5d23-91a0-322debf7ecca
-- title:
--   Theorem 3 up to one project holds with the optimal factor $\frac12$
-- statement:
--   **Theorem 3 up to one project holds with the factor $\frac12$, and $\frac12$ is optimal.**
--
--   Run Greedy (standard or with early stopping, any tie-breaking) with budget $B_G\ge0$ from $\emptyset$, and let $P_0$ be its outcome. Then run MES with cost satisfaction from $P_0$, using:
--
--   - Equal-Split payments;
--   - any pre-allocation profile $b$ (Definition 7);
--   - the resulting minimum voter budget share $\alpha_E$ (Definition 9).
--
--   Then the outcome $P^*$ satisfies $\frac12\alpha_E$-budget EJR+ up to one project (Definition 8 with $k=1$). That is, for every nonempty group $N'$ and every project $q\notin P^*$ approved by all of $N'$, some $i\in N'$ satisfies
--   $$
--   c(A_i\cap P^*)+c(q)\;>\;\frac12\,\alpha_E\,\frac{|N'|\,B}{n}.
--   $$
--
--   No larger uniform factor works: for every $\theta>\frac12$ the guarantee fails for some instance. The paper's Theorem 3 concerns up to two projects with factor $1$, which is false. This result pins down the exact one-project constant.
--
--   **Formalization Note** Stated with the platform definition `EJRPlusK` at factor `αE * (1 / 2)` and `k = 1`.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Theorem 3 (Greedy followed by MES with Equal-Split pre-allocation; EJR+ up to two projects), Definitions 7-9.

import Definitions.hex_56.hex_cb.Def_MixedPB_EJRPlusK
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES

namespace MixedPB

theorem theorem_3_equal_split_half_ejr_plus_up_to_one_project {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (v : GreedyVariant) (B_G : ℝ) (hBG : 0 ≤ B_G)
    (pre Pstar : Finset P) (α αE : ℝ) (π b : Fin n → ℝ)
    (hgreedy : IsGreedyOutcome I v B_G ∅ pre)
    (hequal : IsEqualSplitPayment I pre π)
    (hprofile : IsPreallocationProfile I pre α π b)
    (hmin : IsMinimumVoterBudgetShare I π b αE)
    (hmes : IsCostMESOutcome I pre b Pstar) :
    EJRPlusK I (αE * (1 / 2)) 1 Pstar := by sorry

end MixedPB
