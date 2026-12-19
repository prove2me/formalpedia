-- Prove2me | Theorems.hex_f5.hex_3c.Thm_MixedPB_theorem_3_ejr_plus_k_group_size_factor
-- name    : MixedPB.theorem_3_ejr_plus_k_group_size_factor
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T10:24:54.307261+00:00
-- url     : https://prove2.me/theorems/f53cce26-0e8b-5034-8aab-5fc9090ae887
-- title:
--   Theorem 3 up to $k$ projects with group-size factor $(k+1)/(|N^\prime|+1)$
-- statement:
--   **Theorem 3 up to $k$ projects: a group-size-dependent factor.**
--
--   Run Greedy (standard or with early stopping, any tie-breaking) with budget $B_G\ge0$ from $\emptyset$, and let $P_0$ be its outcome. Then run MES with cost satisfaction from $P_0$, using:
--
--   - Equal-Split payments $\pi$;
--   - any pre-allocation profile $b$ (Definition 7) for these payments;
--   - the resulting minimum voter budget share $\alpha_E=\alpha^{\mathrm{Equal\text{-}Split}}$ (Definition 9).
--
--   Let $P^*$ be the outcome and $k\ge1$. For every group $N'$ of size $g=|N'|\ge k$ and every set $Q$ of exactly $k$ projects approved by all voters of $N'$ and not in $P^*$, some $i\in N'$ satisfies
--   $$
--   c(A_i\cap P^*)+c(Q)\;>\;\frac{k+1}{g+1}\,\alpha_E\,\frac{g\,B}{n}.
--   $$
--
--   Since $\frac{(k+1)g}{g+1}\ge k$ for $g\ge k$, every such group is guaranteed more than $\alpha_E\,k\,B/n$. Together with the full guarantee for groups of size at most $k$, the guaranteed threshold is therefore at least $\alpha_E\min(|N'|,k)\,B/n$. The relative factor $\frac{k+1}{g+1}$ equals $1$ at $g=k$ and decreases with the group size. It complements the uniform factor $(k-1)(1-e^{-1/(k-1)})$ for $k\ge2$, which is better for large groups. For $k=2$, groups of three get the factor $3/4$; the source's factor $1$ fails for such groups.
--
--   **Formalization Note** The statement assumes $1\le k\le|N'|$ and writes the threshold as $\alpha_E\cdot\frac{k+1}{|N'|+1}\cdot|N'|\cdot B/n$.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Theorem 3 (Greedy followed by MES with Equal-Split pre-allocation; EJR+ up to two projects), Definitions 7-9.

import Definitions.hex_56.hex_cb.Def_MixedPB_EJRPlusK
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES

namespace MixedPB

theorem theorem_3_ejr_plus_k_group_size_factor {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (v : GreedyVariant) (B_G : ℝ) (hBG : 0 ≤ B_G)
    (pre Pstar : Finset P) (α αE : ℝ) (π b : Fin n → ℝ)
    (hgreedy : IsGreedyOutcome I v B_G ∅ pre)
    (hequal : IsEqualSplitPayment I pre π)
    (hprofile : IsPreallocationProfile I pre α π b)
    (hmin : IsMinimumVoterBudgetShare I π b αE)
    (hmes : IsCostMESOutcome I pre b Pstar)
    (k : ℕ) (hk : 1 ≤ k) (N' : Finset (Fin n)) (hne : N'.Nonempty) (hkN : k ≤ N'.card)
    (Q : Finset P) (hQ : Q ⊆ commonApproved I N' \ Pstar) (hQc : Q.card = k) :
    ∃ i ∈ N', αE * (((k : ℝ) + 1) / ((N'.card : ℝ) + 1)) * (N'.card : ℝ) * I.budget / (n : ℝ) <
      costSatisfaction I i Pstar + costSet I Q := by sorry

end MixedPB
