-- Prove2me | Theorems.hex_f4.hex_b1.Thm_MixedPB_equal_split_strong_ejr_plus_of_threshold_le_values
-- name    : MixedPB.equal_split_strong_ejr_plus_of_threshold_le_values
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:32:16.285035+00:00
-- url     : https://prove2.me/theorems/f4b13106-4c21-55eb-a773-0b698265729f
-- title:
--   Equal-Split Strong EJR+ when all of $P_0$ has value $\ge v^*$
-- statement:
--   **Equal-Split inherits Strong EJR+ when every pre-selected project is at least as valuable as the threshold.**
--
--   Let $\mathcal R$ be a mixed voting rule containing an MES stage with MES budget $B_{\mathrm{MES}}$, pre-selected set $P_0$ and available budget share $\alpha$. Let $\mu>0$ be an additive satisfaction function (Section 7.2), with values $v(p)=|N_p|\mu(p)/c(p)$ and threshold value $v^*$ for $P_0$ under $B_{\mathrm{MES}}$. Suppose the pre-allocation is Equal-Split, $\pi_i=\sum_{p\in A_i\cap P_0}c(p)/|N_p|$, with minimum voter budget share $\alpha_{\text{Equal-Split}}\ge\alpha$, and that MES (for $\mu$) is run from the resulting budgets. If
--
--   $$
--   v^*\le v(p)\qquad\text{for every } p\in P_0,
--   $$
--
--   then the outcome of $\mathcal R$ satisfies $\alpha_{\text{Equal-Split}}$-budget Strong EJR+ up to any project (Definition 11).
--
--   This is the general-satisfaction counterpart of `equal_split_ejr_plus_of_threshold_le_values`, obtained from Theorem 5 in the same way that Corollary 1's third bullet is obtained from Theorem 2.
--
--   **Formalization Note** The hypotheses mirror the platform statement of Theorem 5 (`theorem_5_value_based_strong_ejr_plus`), with the Value-Based payment replaced by the Equal-Split payment and the condition $v^*\le v(p)$ on $P_0$.
-- source:
--   Baychkov, Brill, Utke, Mixed Voting Rules for Participatory Budgeting: Theorem 5 (Section 7.2, PDF p. 18), Method 4 remark (PDF p. 9: projects with v(p) >= v* are funded identically to Equal-Split), Theorem 3 (PDF p. 12).

import Definitions.hex_c9.hex_60.Def_MixedPB_GeneralSatisfaction
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_23.hex_77.Def_MixedPB_MixedRule
import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit

set_option autoImplicit false

namespace MixedPB

theorem equal_split_strong_ejr_plus_of_threshold_le_values
    {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (G : GeneralSatisfaction I)
    (rules : List (VotingRule n P)) (budgets : List ℝ)
    (initial final : Finset P) (R : VotingRule n P) (B_MES α αE vstar : ℝ)
    (pre mesOut : Finset P) (π b : Fin n → ℝ)
    (hmix : IsMixedExecution I rules budgets initial final)
    (hstage : HasStage I rules budgets initial final R B_MES pre mesOut)
    (hshare : AvailableShare I B_MES pre α)
    (hprofile : IsPreallocationProfile I pre α π b)
    (hES : IsEqualSplitPayment I pre π)
    (hthr : IsThresholdValue I G.μ B_MES pre vstar)
    (hv : ∀ p ∈ pre, vstar ≤ projectValue I G.μ p)
    (hmin : IsMinimumVoterBudgetShare I π b αE)
    (hprinted : α ≤ αE)
    (hmes : IsMESOutcome I G.μ pre b mesOut) :
    StrongEJRPlus I G αE final := by sorry

end MixedPB
