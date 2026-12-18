-- Prove2me | Theorems.hex_ea.hex_d9.Thm_PluralismPairwise_Main_proposition_B_1
-- name    : PluralismPairwise.Main.proposition_B_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:42:17.501482+00:00
-- url     : https://prove2.me/theorems/ead9a5af-f1b2-588f-b83e-8336c6500a88
-- title:
--   Proposition B.1 — proportionality can be perfectly inseparable (corrected: nondegenerate queries)
-- statement:
--   In the explicit two-recipient instance with target shares $1/2,1/2$, the split rules have proportionality utility $0$, the constant rules have utility $-1/2$, and proportionality is perfectly inseparable with margin $1/2$ at every distinct-output query.
--
--   Differences from the source:
--   - correction: the source includes degenerate queries → Lean requires distinct outputs; reason: a positive perfect-inseparability gap is impossible when the outputs coincide
--   - generalization: the source states an existential instance → Lean states the proof's concrete instance and all displayed values; reason: the concrete witness implies the existential
-- source:
--   arXiv:2607.02672v2, Proposition B.1, p. 43 (PDF 44)

import Definitions.hex_2a.hex_a6.Def_PluralismPairwise_Main_Core

namespace PluralismPairwise.Main

/-- arXiv:2607.02672v2, Proposition B.1, p. 43 (PDF 44), in its concrete instance. -/
theorem proposition_B_1 :
    proportional2 Fab = 0 ∧ proportional2 Fba = 0 ∧
    proportional2 Faa = -(1 / 2 : ℝ) ∧ proportional2 Fbb = -(1 / 2 : ℝ) ∧
    PerfectlyInseparablePriority (onePriorityModel proportional2) 0 := by sorry

end PluralismPairwise.Main
