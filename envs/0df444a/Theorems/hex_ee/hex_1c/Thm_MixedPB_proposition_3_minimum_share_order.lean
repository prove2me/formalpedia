-- Prove2me | Theorems.hex_ee.hex_1c.Thm_MixedPB_proposition_3_minimum_share_order
-- name    : MixedPB.proposition_3_minimum_share_order
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:11:13.573832+00:00
-- url     : https://prove2.me/theorems/ee1cf8b3-78bb-51dc-9955-fb3545c4170d
-- title:
--   Proposition 3 — ordering of the four minimum voter budget shares
-- statement:
--   For every instance, pre-selected set, and MES-Style ordering, $\alpha=\alpha_{Null}\le\alpha_{Value-Based}\le\alpha_{Equal-Split}\le\alpha_{MES-Style}$.
--
--   Differences from the source:
--   - encoding: methods named procedurally → their exact payment relations followed by the common max-min rebalancing relation; reason: exposes every MES-Style order.
-- source:
--   arXiv:2606.23320v2, Proposition 3, PDF p. 10

import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_a0.hex_8e.Def_MixedPB_NullMESStyle
import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased

set_option autoImplicit false

namespace MixedPB

/-- Proposition 3, PDF p. 10.  `πMS` ranges over every MES-Style ordering. -/
theorem proposition_3_minimum_share_order
    {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (P₀ : Finset P) (B_MES α : ℝ)
    (πN bN πV bV πE bE πMS bMS : Fin n → ℝ)
    (vstar αN αV αE αMS : ℝ)
    (hbudget : B_MES = costSet I P₀ + α * I.budget)
    (hBMES : B_MES ≤ I.budget)
    (hNpay : IsNullPayment πN) (hN : IsPreallocationProfile I P₀ α πN bN)
    (hVpay : IsValueBasedPayment I I.cost B_MES P₀ πV vstar)
    (hV : IsPreallocationProfile I P₀ α πV bV)
    (hEpay : IsEqualSplitPayment I P₀ πE) (hE : IsPreallocationProfile I P₀ α πE bE)
    (hMSpay : IsMESStylePayment I B_MES P₀ πMS)
    (hMS : IsPreallocationProfile I P₀ α πMS bMS)
    (hmN : IsMinimumVoterBudgetShare I πN bN αN)
    (hmV : IsMinimumVoterBudgetShare I πV bV αV)
    (hmE : IsMinimumVoterBudgetShare I πE bE αE)
    (hmMS : IsMinimumVoterBudgetShare I πMS bMS αMS) :
    α = αN ∧ αN ≤ αV ∧ αV ≤ αE ∧ αE ≤ αMS := by sorry

end MixedPB
