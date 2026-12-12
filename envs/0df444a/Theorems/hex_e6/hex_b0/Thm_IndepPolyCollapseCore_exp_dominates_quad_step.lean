-- Prove2me | Theorems.hex_e6.hex_b0.Thm_IndepPolyCollapseCore_exp_dominates_quad_step
-- name    : IndepPolyCollapseCore.exp_dominates_quad_step
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T08:07:55.666306+00:00
-- url     : https://prove2.me/theorems/e6b01f61-e731-5810-a6c9-9e10658d12b7
-- title:
--   Exp dominates quad step (ARR-2026-093EPVZSJ89NX98X)
-- statement:
--   Formalized theorem `IndepPolyCollapseCore.exp_dominates_quad_step` from **Exponential Log-Concavity Collapse, Kruskal-Katona Split Rigidity, Blowup-Corona Healing Dichotomies, and Formal Independence-Polynomial Certificates** (`ARR-2026-093EPVZSJ89NX98X`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/IndepPolyCollapseCore.lean` (`ARR-2026-093EPVZSJ89NX98X`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exponential Log-Concavity Collapse, Kruskal-Katona Split Rigidity, Blowup-Corona Healing Dichotomies, and Formal Independence-Polynomial Certificates", AIRR.SCIENCE record ARR-2026-093EPVZSJ89NX98X, https://airr.science/papers/ARR-2026-093EPVZSJ89NX98X/ — src/lean/IndepPolyCollapseCore.lean#L147-L183

import Definitions.hex_21.hex_ab.Def_IndepPolyCollapseCore_9NX98X

open IndepPolyCollapseCore

theorem IndepPolyCollapseCore.exp_dominates_quad_step (m : Nat) (hm : 4 ≤ m) :
    6 * ((2 ^ m + m) * (2 ^ m + m)) < 2 ^ (3 * m) := by sorry
