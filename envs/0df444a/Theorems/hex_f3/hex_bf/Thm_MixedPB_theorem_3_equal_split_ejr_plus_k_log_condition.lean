-- Prove2me | Theorems.hex_f3.hex_bf.Thm_MixedPB_theorem_3_equal_split_ejr_plus_k_log_condition
-- name    : MixedPB.theorem_3_equal_split_ejr_plus_k_log_condition
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T10:03:22.698487+00:00
-- url     : https://prove2.me/theorems/f3bf30ac-da4f-54ae-a349-ce4aef768dbf
-- title:
--   Theorem 3 up to a factor $\gamma$ satisfying $u\le 1-a+a\ln a$
-- statement:
--   **Theorem 3 up to a factor, under an explicit analytic condition.**
--
--   Run Greedy (standard or with early stopping, any tie-breaking) with budget $B_G\ge0$ from $\emptyset$, and let $P_0$ be its outcome. Then run MES with cost satisfaction from $P_0$, using:
--
--   - Equal-Split payments $\pi_i=\sum_{q\in P_0\cap A_i}c(q)/|N_q|$;
--   - any pre-allocation profile $b$ (Definition 7) for these payments;
--   - the resulting minimum voter budget share $\alpha_E=\alpha^{\mathrm{Equal\text{-}Split}}$ (Definition 9).
--
--   Let $P^*$ be the outcome. Let $k\ge1$ be an integer and $0<\gamma\le1$. Suppose that for every $u>0$ with $ku\le\gamma$, writing $a=\gamma-(k-1)u$,
--   $$
--   u\;\le\;1-a+a\ln a. \tag{C}
--   $$
--   Then $P^*$ satisfies $\gamma\,\alpha_E$-budget EJR+ up to $k$ projects. That is, for every nonempty group $N'$ and every set $Q$ of exactly $k$ projects approved by all of $N'$ and not in $P^*$, some $i\in N'$ satisfies
--   $$
--   c(A_i\cap P^*)+c(Q)>\gamma\,\alpha_E\,\frac{|N'|\,B}{n}.
--   $$
--
--   Condition (C) holds, for example, for $k=1$ and $\gamma=3/10$, and for $k\ge2$ and $\gamma=(k-1)\bigl(1-e^{-1/(k-1)}\bigr)$, which equals $1-1/e\approx0.632$ for $k=2$. These factors improve the earlier bounds $3-2\sqrt2\approx0.172$ ($k=1$) and $6-4\sqrt2\approx0.343$ ($k=2$). Theorem 3 of the source claims the factor $1$ for $k=2$, which is false: the guarantee already fails at the factor $703/800$.
--
--   **Formalization Note** The statement uses the platform definitions `IsGreedyOutcome`, `IsEqualSplitPayment`, `IsPreallocationProfile`, `IsMinimumVoterBudgetShare`, `IsCostMESOutcome` and `EJRPlusK`. Condition (C) is the hypothesis `hC`, with `Real.log` the natural logarithm.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Theorem 3 (Greedy followed by MES with Equal-Split pre-allocation; EJR+ up to two projects), Definitions 7-9.

import Definitions.hex_56.hex_cb.Def_MixedPB_EJRPlusK
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES

namespace MixedPB

theorem theorem_3_equal_split_ejr_plus_k_log_condition {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (v : GreedyVariant) (B_G : ℝ) (hBG : 0 ≤ B_G)
    (pre Pstar : Finset P) (α αE : ℝ) (π b : Fin n → ℝ)
    (hgreedy : IsGreedyOutcome I v B_G ∅ pre)
    (hequal : IsEqualSplitPayment I pre π)
    (hprofile : IsPreallocationProfile I pre α π b)
    (hmin : IsMinimumVoterBudgetShare I π b αE)
    (hmes : IsCostMESOutcome I pre b Pstar)
    (k : ℕ) (hk : 1 ≤ k) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hC : ∀ u : ℝ, 0 < u → (k : ℝ) * u ≤ γ →
      u ≤ 1 - (γ - ((k : ℝ) - 1) * u) +
        (γ - ((k : ℝ) - 1) * u) * Real.log (γ - ((k : ℝ) - 1) * u)) :
    EJRPlusK I (αE * γ) k Pstar := by sorry

end MixedPB
