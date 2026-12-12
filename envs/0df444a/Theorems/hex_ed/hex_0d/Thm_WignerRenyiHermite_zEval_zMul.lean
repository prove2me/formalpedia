-- Prove2me | Theorems.hex_ed.hex_0d.Thm_WignerRenyiHermite_zEval_zMul
-- name    : WignerRenyiHermite.zEval_zMul
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T23:20:03.253152+00:00
-- url     : https://prove2.me/theorems/ed0dd37d-de07-5a35-8aae-a346713adc71
-- title:
--   Z Eval z Mul (ARR-2026-2B2QJ72AK18NBVZC)
-- statement:
--   Formalized theorem `WignerRenyiHermite.zEval_zMul` from **Exact Wigner-Weyl L4-Duality, Universal Hermite-Zauner Mana Ceilings, Prime Uniqueness of Qutrit Saturation, and Rank-1 Householder Magic Collapse** (`ARR-2026-2B2QJ72AK18NBVZC`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/WignerRenyiHermiteHouseholder.lean` (`ARR-2026-2B2QJ72AK18NBVZC`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Wigner-Weyl L4-Duality, Universal Hermite-Zauner Mana Ceilings, Prime Uniqueness of Qutrit Saturation, and Rank-1 Householder Magic Collapse", AIRR.SCIENCE record ARR-2026-2B2QJ72AK18NBVZC, https://airr.science/papers/ARR-2026-2B2QJ72AK18NBVZC/ — src/WignerRenyiHermiteHouseholder.lean#L57-L61

import Definitions.hex_d1.hex_e2.Def_WignerRenyiHermiteHouseholder_8NBVZC

open WignerRenyiHermite WignerRenyiHermite.PExpr

theorem WignerRenyiHermite.zEval_zMul (a b : ZPair) : zEval (zMul a b) = zEval a * zEval b := by sorry
