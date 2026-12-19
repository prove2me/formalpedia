-- Prove2me | Theorems.hex_e7.hex_1c.Thm_MixedPB_equal_split_ejr_plus_of_voter_thresholds_le_values
-- name    : MixedPB.equal_split_ejr_plus_of_voter_thresholds_le_values
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:06:46.973811+00:00
-- url     : https://prove2.me/theorems/e71c3d3d-10e5-5f69-9a6f-4ec5a554ce14
-- title:
--   Equal-Split satisfies EJR+ under voter-specific threshold conditions
-- statement:
--   Under cost satisfaction, the Equal-Split pre-allocation method guarantees EJR+ up to any project whenever each voter's own threshold value is at most the value of every pre-selected project the voter approves.
--
--   Let $I$ be a participatory-budgeting instance with cost satisfaction, so $v(q)=|N_q|$. Consider a mixed voting rule whose MES stage receives:
--
--   - pre-selected projects $P_0$;
--   - MES budget $B_{MES}$ and available share $\alpha$;
--   - Equal-Split payments $\pi_i=\sum_{q\in P_0\cap A_i}c(q)/|N_q|$, rebalanced into $b$ (Definition 7);
--   - minimum voter budget share $\alpha_E$ (Definition 9).
--
--   Let $v_i^*$ be the voter-specific threshold values (Appendix C). If
--   $$
--   v_i^*\le |N_q|\qquad\text{for every voter } i\text{ and every } q\in P_0\cap A_i ,
--   $$
--   then the final outcome satisfies $\alpha_E$-budget EJR+ up to any project.
--
--   Theorem 3 of the paper (Equal-Split with a scaled guarantee) fails in general. This gives a clean sufficient condition under which Equal-Split inherits the full guarantee of Theorem 2.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), Method 3 (Equal-Split), Theorems 2 and 3, Section 6.3, Appendix C (voter-specific thresholds); arXiv 2606.23320v2

import Definitions.hex_b4.hex_2f.Def_MixedPB_EJRPlus
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_23.hex_77.Def_MixedPB_MixedRule
import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased
import Definitions.hex_e1.hex_b2.Def_MixedPB_AvailableShare
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit

set_option autoImplicit false

open MixedPB

namespace MixedPB

theorem equal_split_ejr_plus_of_voter_thresholds_le_values
    {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P)
    (rules : List (VotingRule n P)) (budgets : List ℝ)
    (initial final : Finset P) (R : VotingRule n P) (B_MES α αE : ℝ)
    (pre mesOut : Finset P) (π b w : Fin n → ℝ)
    (hmix : IsMixedExecution I rules budgets initial final)
    (hstage : HasStage I rules budgets initial final R B_MES pre mesOut)
    (hshare : AvailableShare I B_MES pre α)
    (hprofile : IsPreallocationProfile I pre α π b)
    (hES : IsEqualSplitPayment I pre π)
    (hw : ∀ i, ((¬ ∃ p ∈ I.approvals i, ThresholdEligible I I.cost B_MES pre p) ∧ w i = 0) ∨
      ((∃ p ∈ I.approvals i, ThresholdEligible I I.cost B_MES pre p ∧
          projectValue I I.cost p = w i) ∧
        ∀ q ∈ I.approvals i, ThresholdEligible I I.cost B_MES pre q →
          projectValue I I.cost q ≤ w i))
    (hle : ∀ i, ∀ q ∈ pre ∩ I.approvals i, w i ≤ projectValue I I.cost q)
    (hmin : IsMinimumVoterBudgetShare I π b αE)
    (hmes : IsCostMESOutcome I pre b mesOut) :
    EJRPlus I αE final := by sorry

end MixedPB
