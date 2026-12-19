-- Prove2me | Theorems.hex_e1.hex_d7.Thm_MixedPB_theorem_3_one_project_pairs_fail_above_three_quarters
-- name    : MixedPB.theorem_3_one_project_pairs_fail_above_three_quarters
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T10:35:05.344854+00:00
-- url     : https://prove2.me/theorems/e1d70d30-01e3-5b3c-abba-3fd3862e4218
-- title:
--   Theorem 3 up to one project fails for pairs above factor $3/4$
-- statement:
--   **Theorem 3, one project, groups of at most two voters: no factor above $3/4$.**
--
--   Consider the rule that runs Greedy with budget $B_G\ge0$ from $\emptyset$, obtaining $P_0$, and then runs MES with cost satisfaction from $P_0$ using:
--
--   - Equal-Split payments $\pi$;
--   - a pre-allocation profile $b$ (Definition 7);
--   - the minimum voter budget share $\alpha_E$ (Definition 9).
--
--   For every $\theta>3/4$ it is **not** true that, for every outcome $P^*$, every group $N'$ with $1\le|N'|\le2$ and every project $q\notin P^*$ approved by all of $N'$, some $i\in N'$ satisfies
--   $$
--   c(A_i\cap P^*)+c(q)>\theta\,\alpha_E\,\frac{|N'|\,B}{n}.
--   $$
--
--   The group-size factor $\frac{2}{|N'|+1}$ guarantees the factor $2/3$ for such groups. Hence the best one-project factor for groups of at most two voters lies in $[2/3,\,3/4]$.
--
--   **Formalization Note** The witness has two voters, $B=2$, and the following projects: private projects $r_0,r_1$ of cost $1/2$, and a common project $q$ of cost $1+\delta$ with $\delta=\min(1,2\theta-\tfrac32)$. Standard Greedy runs with $B_G=1$ and selects $\{r_0,r_1\}$. Equal-Split gives $\pi=(\tfrac12,\tfrac12)$, $\alpha=\tfrac12$, $b=(\tfrac12,\tfrac12)$ and $\alpha_E=1$. MES cannot afford $q$, so $P^*=P_0$.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Theorem 3 (Greedy followed by MES with Equal-Split pre-allocation; EJR+ up to two projects), Definitions 7-9.

import Definitions.hex_56.hex_cb.Def_MixedPB_EJRPlusK
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES

namespace MixedPB

theorem theorem_3_one_project_pairs_fail_above_three_quarters (θ : ℝ) (hθ : 3 / 4 < θ) :
    ¬ (∀ {n : ℕ} {P : Type} [Fintype P] [DecidableEq P]
      (I : Instance n P) (v : GreedyVariant) (B_G : ℝ) (hBG : 0 ≤ B_G)
      (pre Pstar : Finset P) (α αE : ℝ) (π b : Fin n → ℝ)
      (hgreedy : IsGreedyOutcome I v B_G ∅ pre)
      (hequal : IsEqualSplitPayment I pre π)
      (hprofile : IsPreallocationProfile I pre α π b)
      (hmin : IsMinimumVoterBudgetShare I π b αE)
      (hmes : IsCostMESOutcome I pre b Pstar)
      (N' : Finset (Fin n)) (hne : N'.Nonempty) (hcard : N'.card ≤ 2)
      (q : P) (hq : q ∈ commonApproved I N' \ Pstar),
      ∃ i ∈ N', αE * θ * (N'.card : ℝ) * I.budget / (n : ℝ) <
        costSatisfaction I i Pstar + I.cost q) := by sorry

end MixedPB
