-- Prove2me | Theorems.hex_fd.hex_52.Thm_MixedPB_proposition_8_equal_split_violation_after_greedy_mod
-- name    : MixedPB.proposition_8_equal_split_violation_after_greedy_mod
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:37:54.914338+00:00
-- url     : https://prove2.me/theorems/fd521c1b-ad92-56c3-8449-b6571ca1831a
-- title:
--   Proposition 8 — Equal-Split can violate EJR up to one project after Greedy (module form)
-- statement:
--   The exact 100-voter, budget-100 instance with costs $48.6,0.14,2.85,1.5,2.31,1.88$ makes Greedy(50,empty) followed by MES Equal-Split(100) violate half-budget EJR up to one project.
--
--   Differences from the source:
--   - encoding: printed decimals → exact rational numbers; reason: no mathematical value changes.
--   - encoding: named project families → a finite inductive project type; reason: the supporter sets, Greedy output, MES output, and violation are identical.
--
--
--   **Formalization Note** This is the statement of `MixedPB.proposition_8_equal_split_violation_after_greedy` verbatim, except that its inline declarations live in the definition module `Definitions.Def_MixedPB_Prop8Data`.
-- source:
--   arXiv:2606.23320v2, Proposition 8, PDF p. 30

import Definitions.hex_8f.hex_36.Def_MixedPB_EJRVariants
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_6d.hex_8e.Def_MixedPB_Prop8Data

set_option autoImplicit false

noncomputable section

namespace MixedPB

attribute [local instance] Classical.propDecidable

/-- Proposition 8, PDFs 30–31, with every printed decimal represented exactly. -/
theorem proposition_8_equal_split_violation_after_greedy_mod :
    ∃ (I : Instance 100 Prop8Project) (π b : Fin 100 → ℝ),
      I.budget = 100 ∧ I.cost = prop8Cost ∧ I.approvals = prop8Approvals ∧
      IsGreedyOutcome I .standard 50 ∅ prop8GreedyOut ∧
      IsEqualSplitPayment I prop8GreedyOut π ∧
      IsPreallocationProfile I prop8GreedyOut (1 / 2) π b ∧
      IsCostMESOutcome I prop8GreedyOut b prop8MESOut ∧
      ¬ EJRk I (1 / 2) 1 prop8MESOut := by sorry

end MixedPB
