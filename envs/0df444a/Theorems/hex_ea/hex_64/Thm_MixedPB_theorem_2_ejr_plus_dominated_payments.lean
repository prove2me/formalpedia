-- Prove2me | Theorems.hex_ea.hex_64.Thm_MixedPB_theorem_2_ejr_plus_dominated_payments
-- name    : MixedPB.theorem_2_ejr_plus_dominated_payments
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:18:35.465746+00:00
-- url     : https://prove2.me/theorems/ea643bd3-0651-5ac4-b63a-f2ddf1874d80
-- title:
--   Theorem 2 (EJR+) for all payments dominated by voter-specific Value-Based prices
-- statement:
--   This strengthens Theorem 2 of the paper (EJR+ up to any project for the Value-Based method, cost satisfaction). It covers every pre-allocation payment rule that charges each voter, per project, at most the voter-specific Value-Based price.
--
--   **Setting.** Let $I$ be a participatory-budgeting instance with cost satisfaction, and let $v(q)=|N_q|$ be the value of a project. Consider a mixed voting rule whose MES stage receives:
--
--   - pre-selected projects $P_0$;
--   - MES budget $B_{MES}$ and available share $\alpha=(B_{MES}-c(P_0))/B$;
--   - outcome $P^*$ of the MES stage.
--
--   Call $q\notin P_0$ eligible if $c(U(q))+c(q)\le B_{MES}$, where $U(q)=\{q'\in P_0:v(q')\ge v(q)\}$. Let
--   $$
--   v_i^*=\max\{v(q): q\in A_i\text{ eligible}\}\qquad(v_i^*=0\text{ if there is none}).
--   $$
--   Suppose voter $i$ pays $x_{iq}$ for each $q\in P_0\cap A_i$, with
--   $$
--   0\le x_{iq}\le\frac{c(q)}{\max\{|N_q|,v_i^*\}},\qquad \pi_i=\sum_{q\in P_0\cap A_i}x_{iq}.
--   $$
--   The MES voter budgets $b$ are obtained from $\pi$ by rebalancing (Definition 7). Let $\alpha_M$ be the minimum voter budget share (Definition 9), and assume $\alpha\le\alpha_M$.
--
--   **Conclusion.** The final outcome satisfies $\alpha_M$-budget EJR+ up to any project.
--
--   **Special cases.** This includes the Null method ($x=0$, Theorem 1), the Value-Based method (Theorem 2), and the voter-specific Value-Based method of Appendix C.
--
--   **Formalization Note** Obtained from the Strong EJR+ version for dominated payments, using that Strong EJR+ under cost satisfaction implies EJR+.
-- source:
--   Generalization of Theorem 2 (EJR+ for Value-Based) of Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), covering Theorem 1 (Null) and Appendix C (voter-specific thresholds); arXiv 2606.23320v2

import Definitions.hex_b4.hex_2f.Def_MixedPB_EJRPlus
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_23.hex_77.Def_MixedPB_MixedRule
import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased
import Definitions.hex_e1.hex_b2.Def_MixedPB_AvailableShare

set_option autoImplicit false

open MixedPB

namespace MixedPB

theorem theorem_2_ejr_plus_dominated_payments {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P)
    (rules : List (VotingRule n P)) (budgets : List ℝ)
    (initial final : Finset P) (R : VotingRule n P) (B_MES α αV : ℝ)
    (pre mesOut : Finset P) (π b w : Fin n → ℝ)
    (hmix : IsMixedExecution I rules budgets initial final)
    (hstage : HasStage I rules budgets initial final R B_MES pre mesOut)
    (hshare : AvailableShare I B_MES pre α)
    (hprofile : IsPreallocationProfile I pre α π b)
    (hw : ∀ i, ((¬ ∃ p ∈ I.approvals i, ThresholdEligible I I.cost B_MES pre p) ∧ w i = 0) ∨
      ((∃ p ∈ I.approvals i, ThresholdEligible I I.cost B_MES pre p ∧
          projectValue I I.cost p = w i) ∧
        ∀ q ∈ I.approvals i, ThresholdEligible I I.cost B_MES pre q →
          projectValue I I.cost q ≤ w i))
    (x : Fin n → P → ℝ)
    (hx : ∀ i q, 0 ≤ x i q ∧ x i q ≤ I.cost q / max (projectValue I I.cost q) (w i))
    (hπ : π = fun i => ∑ q ∈ pre ∩ I.approvals i, x i q)
    (hmin : IsMinimumVoterBudgetShare I π b αV)
    (hprinted : α ≤ αV)
    (hmes : IsCostMESOutcome I pre b mesOut) :
    EJRPlus I αV final := by sorry

end MixedPB
