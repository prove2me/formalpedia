-- Prove2me | Theorems.hex_f6.hex_ab.Thm_BudgetWelfare_proposition_1_no_neutral_decomposable_truthful
-- name    : BudgetWelfare.proposition_1_no_neutral_decomposable_truthful
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:25:49.605468+00:00
-- url     : https://prove2.me/theorems/f6abea8c-f2a0-5214-805a-110a3cd0a242
-- title:
--   Proposition 1 — no neutral decomposable mechanism is truthful
-- statement:
--   **Proposition 1.** No neutral and decomposable budget aggregation mechanism is truthful.
--
--   Differences from the source:
--   - encoding: profiles, votes and mechanisms → `Profile n m` (votes in `stdSimplex ℝ (Fin m)`, 0-based `Fin` indices) and `Mechanism` with values in ℝ^m; reason: same objects; the simplex condition on mechanism outputs is `IsMechanism`, and every axiom quantifies over n ≥ 1, m ≥ 2
-- source:
--   Cembrano, Freeman, Schmidt-Kraepelin, Utke, Social Welfare in Budget Aggregation, arXiv:2602.23027v2, Proposition 1, p. 7 (PDF p. 8)

import Mathlib
import Definitions.hex_6a.hex_27.Def_BudgetWelfare_Axioms
import Definitions.hex_ba.hex_32.Def_BudgetWelfare_Decomposable

namespace BudgetWelfare

/-- **Proposition 1** (arXiv:2602.23027v2, p. 7, PDF p. 8): no neutral and decomposable budget
aggregation mechanism is truthful. -/
theorem proposition_1_no_neutral_decomposable_truthful (A : Mechanism) (hA : IsMechanism A)
    (hneutral : Neutral A) (hdec : Decomposable A) : ¬ Truthful A := by sorry

end BudgetWelfare
