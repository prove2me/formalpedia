-- Prove2me | Theorems.hex_f5.hex_b2.Thm_MixedPB_equal_split_ejr_plus_of_threshold_le_values
-- name    : MixedPB.equal_split_ejr_plus_of_threshold_le_values
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:30:49.864488+00:00
-- url     : https://prove2.me/theorems/f5b2bb2b-2910-5bff-b086-cfb1157454c4
-- title:
--   Equal-Split EJR+ when all of $P_0$ has value $\ge v^*$ (repairs Thm 3)
-- statement:
--   **A positive replacement for Theorem 3: Equal-Split is proportional when every pre-selected project is at least as valuable as the threshold.**
--
--   Let $\mathcal R$ be a mixed voting rule containing $\mathrm{MES}_{\text{Equal-Split}}$ with MES budget $B_{\mathrm{MES}}$, pre-selected set $P_0$, available budget share $\alpha$, and minimum voter budget share $\alpha_{\text{Equal-Split}}\ge\alpha$. Use cost satisfaction, so $v(p)=|N_p|$, and let $v^*$ be the threshold value of $P_0$ under $B_{\mathrm{MES}}$. If
--
--   $$
--   v^*\le v(p)\qquad\text{for every } p\in P_0,
--   $$
--
--   then the outcome of $\mathcal R$ satisfies $\alpha_{\text{Equal-Split}}$-budget EJR+ up to any project.
--
--   Theorem 3 of the paper claims the weaker guarantee "EJR+ up to any 2 projects" for $\mathrm{MES}_{\text{Equal-Split}}$ whenever $P_0$ is chosen by Greedy, and that claim is refuted on the platform. This theorem isolates a condition under which Equal-Split inherits the stronger guarantee of Theorem 2. Under that condition the Equal-Split and Value-Based payment profiles coincide, which is the argument the paper uses for Corollary 1 (multiwinner case).
--
--   **Formalization Note** The hypotheses mirror the platform statement of Theorem 2 (`theorem_2_value_based_ejr_plus`), with the Value-Based payment replaced by the Equal-Split payment, the threshold value $v^*$ and the condition $v^*\le v(p)$ on $P_0$.
-- source:
--   Baychkov, Brill, Utke, Mixed Voting Rules for Participatory Budgeting: Theorem 3 (PDF p. 12, refuted on the platform), Method 4 remark (PDF p. 9: projects with v(p) >= v* are funded identically to Equal-Split), Theorem 2 (PDF p. 11) and the proof of Corollary 1 (Appendix A: "the Equal-Split and Value-Based methods are equivalent when ... the value of every project in P0 is weakly higher than the threshold value").

import Definitions.hex_b4.hex_2f.Def_MixedPB_EJRPlus
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_23.hex_77.Def_MixedPB_MixedRule
import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit

set_option autoImplicit false

namespace MixedPB

theorem equal_split_ejr_plus_of_threshold_le_values
    {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (rules : List (VotingRule n P)) (budgets : List ℝ)
    (initial final : Finset P) (R : VotingRule n P) (B_MES α αE vstar : ℝ)
    (pre mesOut : Finset P) (π b : Fin n → ℝ)
    (hmix : IsMixedExecution I rules budgets initial final)
    (hstage : HasStage I rules budgets initial final R B_MES pre mesOut)
    (hshare : AvailableShare I B_MES pre α)
    (hprofile : IsPreallocationProfile I pre α π b)
    (hES : IsEqualSplitPayment I pre π)
    (hthr : IsThresholdValue I I.cost B_MES pre vstar)
    (hv : ∀ p ∈ pre, vstar ≤ projectValue I I.cost p)
    (hmin : IsMinimumVoterBudgetShare I π b αE)
    (hprinted : α ≤ αE)
    (hmes : IsCostMESOutcome I pre b mesOut) :
    EJRPlus I αE final := by sorry

end MixedPB
