-- Prove2me | Theorems.hex_f4.hex_9e.Thm_BeyondLowerQuota_proposition_19_proportional_elimination
-- name    : BeyondLowerQuota.proposition_19_proportional_elimination
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:10:04.554493+00:00
-- url     : https://prove2.me/theorems/f49e30c6-1e57-5173-983c-a5fc181021eb
-- title:
--   Proposition 19 — the Proportional Elimination Rule satisfies UQ, JNQ and EJR+
-- statement:
--   On every instance, every (possibly not exhaustive) committee $W$ produced by the Proportional Elimination Rule, from any GJCR outcome and under any tie-breaking, satisfies UQ, JNQ and EJR+ (all with quotas for the target size $k$).
--
--   Differences from the source:
--   - encoding: the execution of the rule with ties broken arbitrarily → every run (sequence of sets related by the rule's step relation); reason: covers every tie-breaking, as the paper's rule does
-- source:
--   Baychkov, Lackner, Maly, Nardi, Peters, Beyond Lower Quota: Avoiding Overrepresentation in Multi-Winner Voting, arXiv:2606.19968v1, Proposition 19, printed p. 16 (PDF p. 17)

import Mathlib
import Definitions.hex_f9.hex_89.Def_BeyondLowerQuota_EliminationRules

namespace BeyondLowerQuota

variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]

/-- **Proposition 19** (arXiv:2606.19968v1, printed p. 16, PDF p. 17). The (possibly not
exhaustive) committee `W` produced by the Proportional Elimination Rule satisfies UQ, JNQ and EJR+:
for every GJCR outcome it starts from and every way of breaking ties, the committee it outputs
satisfies all three properties, where quotas use the target size `k`. -/
theorem proposition_19_proportional_elimination (E : Election V C) (W : Finset C)
    (hW : E.PEROutcome W) : E.UQ W ∧ E.JNQ W ∧ E.EJRPlus W := by sorry

end BeyondLowerQuota
