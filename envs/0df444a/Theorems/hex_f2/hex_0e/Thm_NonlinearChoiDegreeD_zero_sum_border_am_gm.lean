-- Prove2me | Theorems.hex_f2.hex_0e.Thm_NonlinearChoiDegreeD_zero_sum_border_am_gm
-- name    : NonlinearChoiDegreeD.zero_sum_border_am_gm
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:13:09.76578+00:00
-- url     : https://prove2.me/theorems/f20e4f85-49da-5fbe-8830-f25d9f34a5bb
-- title:
--   Zero sum border am gm: Exact cleared-denominator AM-GM bound for the 4x4 zero-sum border operator `H`:
-- statement:
--   Exact cleared-denominator AM-GM bound for the 4x4 zero-sum border operator `H`:
--       `4 * (s1 * s2 - t^2) <= (s1 + s2)^2`, proving `lambda_max(H) = (1/2) * sqrt(det S) <= Tr(S) / 4`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonlinearChoiDegreeD.zero_sum_border_am_gm` from `src/lean/NonlinearChoiDegreeD.lean` (`ARR-2026-1S5Q3AY1B588JV9H`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Degree-d Nonlinear Choi-Jamiolkowski Equivalence, Sharp k-Positivity Staircases, and Cubic Schur-Weyl Thresholds", AIRR.SCIENCE record ARR-2026-1S5Q3AY1B588JV9H, https://airr.science/papers/ARR-2026-1S5Q3AY1B588JV9H/ — src/lean/NonlinearChoiDegreeD.lean#L226-L242

import Definitions.hex_64.hex_cb.Def_NonlinearChoiDegreeD_88JV9H

open NonlinearChoiDegreeD

theorem NonlinearChoiDegreeD.zero_sum_border_am_gm (s1 s2 t : Int) :
    4 * (s1 * s2 - t * t) ≤ (s1 + s2) * (s1 + s2) := by sorry
