-- Prove2me | Theorems.hex_e2.hex_01.Thm_MixedPB_theorem_2_value_based_ejr_plus
-- name    : MixedPB.theorem_2_value_based_ejr_plus
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:12:43.172721+00:00
-- url     : https://prove2.me/theorems/e2013800-ec04-5ab2-baaf-0198e0705367
-- title:
--   Theorem 2 — Value-Based MES guarantees its minimum-share EJR+
-- statement:
--   Every mixed execution containing MES with Value-Based pre-allocation, at any position and under every MES tie-breaking, has a final output satisfying $\alpha_{Value-Based}$-budget EJR+ up to any project, assuming the printed $\alpha_{Value-Based}\ge\alpha$.
--
--   Differences from the source:
--   - reading: EJR+ voter groups → nonempty groups; reason: avoids the unsatisfiable empty-group reading.
--   - encoding: algorithms and the threshold maximum → run/stage relations and an attained finite maximum (zero only when no candidate exists); reason: preserves all tie-breakings and the printed threshold convention.
-- source:
--   arXiv:2606.23320v2, Theorem 2, PDF p. 11

import Definitions.hex_b4.hex_2f.Def_MixedPB_EJRPlus
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_23.hex_77.Def_MixedPB_MixedRule
import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased

set_option autoImplicit false

namespace MixedPB

/-- Theorem 2, PDF p. 11, the paper's main theoretical result. -/
theorem theorem_2_value_based_ejr_plus
    {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (rules : List (VotingRule n P)) (budgets : List ℝ)
    (initial final : Finset P) (R : VotingRule n P) (B_MES α αV vstar : ℝ)
    (pre mesOut : Finset P) (π b : Fin n → ℝ)
    (hmix : IsMixedExecution I rules budgets initial final)
    (hstage : HasStage I rules budgets initial final R B_MES pre mesOut)
    (hshare : AvailableShare I B_MES pre α)
    (hprofile : IsPreallocationProfile I pre α π b)
    (hvalue : IsValueBasedPayment I I.cost B_MES pre π vstar)
    (hmin : IsMinimumVoterBudgetShare I π b αV)
    (hprinted : α ≤ αV)
    (hmes : IsCostMESOutcome I pre b mesOut) :
    EJRPlus I αV final := by sorry

end MixedPB
