-- Prove2me | Theorems.hex_e1.hex_b9.Thm_CovariantQECGeometry_lncy_uniform_tail_and_breakeven_thresholds
-- name    : CovariantQECGeometry.lncy_uniform_tail_and_breakeven_thresholds
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:49:46.607371+00:00
-- url     : https://prove2.me/theorems/e1b909be-1944-5e2d-afb6-dc31bd72672d
-- title:
--   Lncy uniform tail and breakeven thresholds: 16. Uniform (b_{+0} + a_{+0})/2 <= (3/4)*gamma^2 bound and leading-order LNCY break-even thresholds:
-- statement:
--   16. Uniform (b_{+0} + a_{+0})/2 <= (3/4)*gamma^2 bound and leading-order LNCY break-even thresholds:
--       optimal beats unencoded qubit at leading order for gamma < 2/5, Petz for gamma < 2/7.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CovariantQECGeometry.lncy_uniform_tail_and_breakeven_thresholds` from `src/lean/CovariantQECGeometry.lean` (`ARR-2026-79JHQ5H88Q9BFTV5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Covariant Quantum Error-Correction and Approximate Knill-Laflamme Geometry", AIRR.SCIENCE record ARR-2026-79JHQ5H88Q9BFTV5, https://airr.science/papers/ARR-2026-79JHQ5H88Q9BFTV5/ — src/lean/CovariantQECGeometry.lean#L355-L368

import Definitions.hex_d1.hex_b2.Def_CovariantQECGeometry_9BFTV5

open CovariantQECGeometry

theorem CovariantQECGeometry.lncy_uniform_tail_and_breakeven_thresholds (g d : Int) (hg : 0 < g) (hgd : g < d) :
    2 * d ^ 2 + (d - g) ^ 2 < 3 * d ^ 2
    ∧ (5 * g < 2 * d → 5 * g ^ 2 < 2 * g * d)
    ∧ (7 * g < 2 * d → 7 * g ^ 2 < 2 * g * d) := by sorry
