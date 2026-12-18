-- Prove2me | Theorems.hex_e6.hex_72.Thm_BudgetWelfare_proposition_8_decomposable_pub
-- name    : BudgetWelfare.proposition_8_decomposable_pub
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:20:42.659485+00:00
-- url     : https://prove2.me/theorems/e672e29d-cc16-54a1-a5f0-a7346fcba2af
-- title:
--   Proposition 8 — decomposable mechanisms satisfy proportional upper bounds
-- statement:
--   **Proposition 8.** Every decomposable mechanism satisfies proportional upper bounds.
--
--   Differences from the source:
--   - encoding: profiles, votes and mechanisms → `Profile n m` (votes in `stdSimplex ℝ (Fin m)`, 0-based `Fin` indices) and `Mechanism` with values in ℝ^m; reason: same objects; the simplex condition on mechanism outputs is `IsMechanism`, and every axiom quantifies over n ≥ 1, m ≥ 2
-- source:
--   Cembrano, Freeman, Schmidt-Kraepelin, Utke, Social Welfare in Budget Aggregation, arXiv:2602.23027v2, Proposition 8, p. 29 (PDF p. 30)

import Mathlib
import Definitions.hex_ba.hex_32.Def_BudgetWelfare_Decomposable
import Definitions.hex_38.hex_cc.Def_BudgetWelfare_PropUpperBounds

namespace BudgetWelfare

/-- **Proposition 8** (arXiv:2602.23027v2, p. 29, PDF p. 30): every decomposable mechanism
satisfies proportional upper bounds. -/
theorem proposition_8_decomposable_pub (A : Mechanism) (hdec : Decomposable A) :
    PropUpperBounds A := by sorry

end BudgetWelfare
