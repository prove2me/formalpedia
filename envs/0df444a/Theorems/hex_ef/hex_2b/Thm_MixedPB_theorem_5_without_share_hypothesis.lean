-- Prove2me | Theorems.hex_ef.hex_2b.Thm_MixedPB_theorem_5_without_share_hypothesis
-- name    : MixedPB.theorem_5_without_share_hypothesis
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:51:43.561191+00:00
-- url     : https://prove2.me/theorems/ef2bc4bb-da9b-5c1e-9a93-1a96fc57ec83
-- title:
--   Theorem 5 without the hypothesis α ≤ α^VB
-- statement:
--   Theorem 5 holds without its explicit hypothesis $\alpha^{\mathrm{Value\text{-}Based}}\ge\alpha$, because that inequality is automatic.
--
--   **Source.** Theorem 5 states: consider a mixed voting rule containing $\mathrm{MES}^{\mathrm{Value\text{-}Based}}$ with available budget share $\alpha$ and minimum voter budget share $\alpha^{\mathrm{Value\text{-}Based}}\ge\alpha$. Then the outcome satisfies $\alpha^{\mathrm{Value\text{-}Based}}$-budget Strong EJR+ up to any project.
--
--   **This statement.** The same conclusion holds with the hypothesis $\alpha^{\mathrm{Value\text{-}Based}}\ge\alpha$ removed. With nonnegative payments, the uniform profile $b_i=\alpha B/n$ is a feasible competitor in the rebalancing step, so the rebalanced minimum endowment is at least $\alpha B/n$. This is the lower bound of Observation 2, and it needs only $\pi_i\ge0$.
--
--   So for a mixed rule containing $\mathrm{MES}^{\mathrm{Value\text{-}Based}}$, the outcome always satisfies $\alpha^{\mathrm{Value\text{-}Based}}$-budget Strong EJR+ up to any project, with no condition on the shares.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), Theorem 5 (Section 7.2) and Observation 2 (lower bound alpha <= alpha^M); arXiv 2606.23320v2

import Definitions.hex_c9.hex_60.Def_MixedPB_GeneralSatisfaction
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_23.hex_77.Def_MixedPB_MixedRule
import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased

set_option autoImplicit false

open MixedPB

namespace MixedPB

theorem theorem_5_without_share_hypothesis
    {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (G : GeneralSatisfaction I)
    (rules : List (VotingRule n P)) (budgets : List ℝ)
    (initial final : Finset P) (R : VotingRule n P) (B_MES α αV vstar : ℝ)
    (pre mesOut : Finset P) (π b : Fin n → ℝ)
    (hmix : IsMixedExecution I rules budgets initial final)
    (hstage : HasStage I rules budgets initial final R B_MES pre mesOut)
    (hshare : AvailableShare I B_MES pre α)
    (hprofile : IsPreallocationProfile I pre α π b)
    (hvalue : IsValueBasedPayment I G.μ B_MES pre π vstar)
    (hmin : IsMinimumVoterBudgetShare I π b αV)
    (hmes : IsMESOutcome I G.μ pre b mesOut) :
    StrongEJRPlus I G αV final := by sorry

end MixedPB
