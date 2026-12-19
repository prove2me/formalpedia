-- Prove2me | Theorems.hex_ee.hex_6e.Thm_MixedPB_theorem_3_ejr_plus_k_fails_above_one_minus_one_over_four_k
-- name    : MixedPB.theorem_3_ejr_plus_k_fails_above_one_minus_one_over_four_k
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T12:09:03.904904+00:00
-- url     : https://prove2.me/theorems/ee6ecafe-6a63-5223-a635-e30591ee74e5
-- title:
--   Theorem 3 up to $k$ projects fails above factor $1-\frac{1}{4k}$
-- statement:
--   **For EJR+ up to $k$ projects, the rule of Theorem 3 has no guarantee above $1-\frac1{4k}$.**
--
--   Fix $k\ge1$ and a factor $\theta>1-\frac1{4k}$. Consider the rule of Theorem 3:
--
--   - run standard Greedy with budget $B_G\ge0$ from $\emptyset$, and let $P_0$ be its outcome;
--   - pre-allocate with Equal-Split payments and any pre-allocation profile $b$ (Definition 7);
--   - run MES with cost satisfaction from $P_0$, with any tie-breaking, and let $P^*$ be the outcome.
--
--   Let $\alpha_E$ be the minimum voter budget share (Definition 9). Then there is an instance on which this rule's outcome $P^*$ violates $\theta\alpha_E$-budget EJR+ up to $k$ projects (Definition 8). In that instance there are a nonempty group $N'$ and $k$ projects $q_1,\dots,q_k\notin P^*$, all approved by every member of $N'$, such that every $i\in N'$ has
--   $$
--   c(A_i\cap P^*)+\sum_{t=1}^k c(q_t)\;\le\;\theta\,\alpha_E\,\frac{|N'|\,B}{n}.
--   $$
--
--   This sharpens the bound $1-\frac1{4k+2}$. For $k=2$ it gives $\frac78$, which improves the earlier $\frac{703}{800}$. The best uniform factor for EJR+ up to $k$ projects therefore lies between about $1-\frac{0.52}{k}$ (the rate-chain lower bounds, e.g. $0.7255$, $0.8225$, $0.869$ for $k=2,3,4$) and $1-\frac1{4k}$.
--
--   **Formalization Note** The negation is taken over all instances and all inputs of the rule. The counterexample uses the standard Greedy variant. Its size grows as $\theta$ approaches $1-\frac1{4k}$.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Theorem 3 (Greedy followed by MES with Equal-Split pre-allocation; EJR+ up to two projects), Definitions 7-9; tightness of the factor.

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_56.hex_cb.Def_MixedPB_EJRPlusK

set_option autoImplicit false

open MixedPB

namespace MixedPB

theorem theorem_3_ejr_plus_k_fails_above_one_minus_one_over_four_k (k : ℕ) (hk : 1 ≤ k) (θ : ℝ)
    (hθ : 1 - 1 / (4 * (k : ℝ)) < θ) :
    ¬ (∀ {n : ℕ} {P : Type} [Fintype P] [DecidableEq P]
      (I : Instance n P) (v : GreedyVariant) (B_G : ℝ) (hBG : 0 ≤ B_G)
      (pre Pstar : Finset P) (α αE : ℝ) (π b : Fin n → ℝ)
      (hgreedy : IsGreedyOutcome I v B_G ∅ pre)
      (hequal : IsEqualSplitPayment I pre π)
      (hprofile : IsPreallocationProfile I pre α π b)
      (hmin : IsMinimumVoterBudgetShare I π b αE)
      (hmes : IsCostMESOutcome I pre b Pstar),
      EJRPlusK I (θ * αE) k Pstar) := by sorry

end MixedPB
