-- Prove2me | Theorems.hex_f0.hex_ed.Thm_MixedPB_theorem_3_one_project_group_size_factor
-- name    : MixedPB.theorem_3_one_project_group_size_factor
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T10:21:16.521217+00:00
-- url     : https://prove2.me/theorems/f0ed0a3e-bcda-589b-90b7-dcec6a3a99be
-- title:
--   Theorem 3 up to one project with group-size factor $2/(|N^\prime|+1)$
-- statement:
--   **Theorem 3, one-project version: a group-size-dependent guarantee.**
--
--   Run Greedy (standard or with early stopping, any tie-breaking) with budget $B_G\ge0$ from $\emptyset$, and let $P_0$ be its outcome. Then run MES with cost satisfaction from $P_0$, using:
--
--   - Equal-Split payments $\pi$;
--   - any pre-allocation profile $b$ (Definition 7) for these payments;
--   - the resulting minimum voter budget share $\alpha_E=\alpha^{\mathrm{Equal\text{-}Split}}$ (Definition 9).
--
--   Let $P^*$ be the outcome. Then for every nonempty group $N'$ of size $g=|N'|$ and every project $q\notin P^*$ approved by all voters of $N'$, some $i\in N'$ satisfies
--   $$
--   c(A_i\cap P^*)+c(q)\;>\;\frac{2}{g+1}\,\alpha_E\,\frac{g\,B}{n}.
--   $$
--
--   So singleton groups receive the full guarantee $\alpha_E B/n$, and groups of two receive the factor $2/3$. Every group receives at least $\alpha_E B/n$, because $2g/(g+1)\ge1$. The factor $2/3$ cannot be improved in general: the one-project guarantee fails for every factor above $2/3$, with a witness group of size three.
--
--   **Formalization Note** The threshold is written as $\alpha_E\cdot\frac{2}{|N'|+1}\cdot|N'|\cdot B/n$, with `costSatisfaction` for $c(A_i\cap P^*)$.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Theorem 3 (Greedy followed by MES with Equal-Split pre-allocation; EJR+ up to two projects), Definitions 7-9.

import Definitions.hex_56.hex_cb.Def_MixedPB_EJRPlusK
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES

namespace MixedPB

theorem theorem_3_one_project_group_size_factor {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (v : GreedyVariant) (B_G : ℝ) (hBG : 0 ≤ B_G)
    (pre Pstar : Finset P) (α αE : ℝ) (π b : Fin n → ℝ)
    (hgreedy : IsGreedyOutcome I v B_G ∅ pre)
    (hequal : IsEqualSplitPayment I pre π)
    (hprofile : IsPreallocationProfile I pre α π b)
    (hmin : IsMinimumVoterBudgetShare I π b αE)
    (hmes : IsCostMESOutcome I pre b Pstar)
    (N' : Finset (Fin n)) (hne : N'.Nonempty)
    (q : P) (hq : q ∈ commonApproved I N' \ Pstar) :
    ∃ i ∈ N', αE * (2 / ((N'.card : ℝ) + 1)) * (N'.card : ℝ) * I.budget / (n : ℝ) <
      costSatisfaction I i Pstar + I.cost q := by sorry

end MixedPB
