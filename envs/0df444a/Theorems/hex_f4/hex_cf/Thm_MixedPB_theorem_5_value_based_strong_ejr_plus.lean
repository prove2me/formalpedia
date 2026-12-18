-- Prove2me | Theorems.hex_f4.hex_cf.Thm_MixedPB_theorem_5_value_based_strong_ejr_plus
-- name    : MixedPB.theorem_5_value_based_strong_ejr_plus
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:13:08.929631+00:00
-- url     : https://prove2.me/theorems/f4cfbf8c-d4b1-5360-aae5-daec1346f9c9
-- title:
--   Theorem 5 — Value-Based MES guarantees Strong EJR+
-- statement:
--   Under common positive additive satisfaction for supporters and zero satisfaction off approvals, every mixed execution containing MES Value-Based has a final output satisfying $\alpha_{Value-Based}$-budget Strong EJR+ up to any project, assuming $\alpha_{Value-Based}\ge\alpha$.
--
--   Differences from the source:
--   - reading: common supporter satisfaction is not explicitly declared positive → $\mu(p)>0$ for every project; reason: the displayed payment and Strong EJR+ denominators are otherwise undefined, and Lean's division by zero would change the claim.
--   - encoding: algorithms → run and stage relations; reason: retains every MES tie-breaking, position, and later rule.
-- source:
--   arXiv:2606.23320v2, Theorem 5, PDF p. 18

import Definitions.hex_c9.hex_60.Def_MixedPB_GeneralSatisfaction
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_23.hex_77.Def_MixedPB_MixedRule
import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased

set_option autoImplicit false

namespace MixedPB

/-- Theorem 5, PDF p. 18.  `GeneralSatisfaction.positive` records the source-backed
`μ(p) > 0` reading and prevents totalized division from changing Definition 11. -/
theorem theorem_5_value_based_strong_ejr_plus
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
    (hprinted : α ≤ αV)
    (hmes : IsMESOutcome I G.μ pre b mesOut) :
    StrongEJRPlus I G αV final := by sorry

end MixedPB
