-- Prove2me | Theorems.hex_e2.hex_af.Thm_MixedPB_theorem_3_with_group_size_capped_at_k
-- name    : MixedPB.theorem_3_with_group_size_capped_at_k
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:21:41.925985+00:00
-- url     : https://prove2.me/theorems/e2af11a2-2df8-5b31-9e44-9e3a7a6f0faf
-- title:
--   Theorem 3 with group size capped at $k$: threshold $\alpha_E\min\{|N^\prime|,k\}B/n$
-- statement:
--   **Theorem 3 holds once the group size is capped at $k$.**
--
--   Run Greedy (standard or with early stopping, any tie-breaking) with budget $B_G\ge0$ from $\emptyset$, and let $P_0$ be its outcome. Then run MES with cost satisfaction from $P_0$, using:
--
--   - Equal-Split payments $\pi_i=\sum_{q\in P_0\cap A_i}c(q)/|N_q|$;
--   - any pre-allocation profile $b$ (Definition 7) for these payments;
--   - the resulting minimum voter budget share $\alpha_E=\alpha^{\mathrm{Equal\text{-}Split}}$ (Definition 9).
--
--   Let $P^*$ be the outcome and $k\ge1$. Then for every nonempty group $N'$ and every set $Q$ of exactly $k$ projects approved by all of $N'$ and not in $P^*$, some $i\in N'$ satisfies
--   $$
--   c(A_i\cap P^*)+c(Q)\;>\;\alpha_E\,\frac{\min\{|N'|,k\}\,B}{n}.
--   $$
--
--   Theorem 3 of the source (PDF p. 12) claims this with $|N'|$ in place of $\min\{|N'|,k\}$, for $k=2$. For groups of at most $k$ voters the two coincide ([groups of at most $k$](p2m:theorem/5d185cd3-05c0-5d96-8542-036231570b7a)). For larger groups the cap is necessary: the claimed bound fails for some group of $k+1$ voters ([counterexample](p2m:theorem/538ce4a2-2015-5560-bd5e-a6f210b82dd2)). With $|N'|=k+1$, the bound proved here is $k/(k+1)$ of the claimed one.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Theorem 3 (PDF p. 12) and its proof (Appendix A); Definitions 7-9

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare

set_option autoImplicit false

open MixedPB

namespace MixedPB

theorem theorem_3_with_group_size_capped_at_k {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (v : GreedyVariant) (B_G : ℝ) (hBG : 0 ≤ B_G)
    (pre Pstar : Finset P) (α αE : ℝ) (π b : Fin n → ℝ)
    (hgreedy : IsGreedyOutcome I v B_G ∅ pre)
    (hequal : IsEqualSplitPayment I pre π)
    (hprofile : IsPreallocationProfile I pre α π b)
    (hmin : IsMinimumVoterBudgetShare I π b αE)
    (hmes : IsCostMESOutcome I pre b Pstar)
    (k : ℕ) (hk : 1 ≤ k) (N' : Finset (Fin n)) (hne : N'.Nonempty)
    (Q : Finset P) (hQ : Q ⊆ commonApproved I N' \ Pstar) (hQc : Q.card = k) :
    ∃ i ∈ N', αE * ((min N'.card k : ℕ) : ℝ) * I.budget / (n : ℝ) <
      costSatisfaction I i Pstar + costSet I Q := by sorry

end MixedPB
