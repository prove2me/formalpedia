-- Prove2me | Theorems.hex_ec.hex_35.Thm_NonlinearChoiDegreeD_cubic_choi_multiplicity_sum
-- name    : NonlinearChoiDegreeD.cubic_choi_multiplicity_sum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:13:49.286871+00:00
-- url     : https://prove2.me/theorems/ec355ff2-5a26-5914-8e46-5f6a278cf5b5
-- title:
--   Cubic choi multiplicity sum: Exact cleared-denominator multiplicity sum of the `3*n^2` contraction subspace in Theorem 6.1:
-- statement:
--   Exact cleared-denominator multiplicity sum of the `3*n^2` contraction subspace in Theorem 6.1:
--       `n(n-1) + n(n+1) + n(n-1)/2 + n(n+1)/2 = 3*n^2`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonlinearChoiDegreeD.cubic_choi_multiplicity_sum` from `src/lean/NonlinearChoiDegreeD.lean` (`ARR-2026-1S5Q3AY1B588JV9H`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Degree-d Nonlinear Choi-Jamiolkowski Equivalence, Sharp k-Positivity Staircases, and Cubic Schur-Weyl Thresholds", AIRR.SCIENCE record ARR-2026-1S5Q3AY1B588JV9H, https://airr.science/papers/ARR-2026-1S5Q3AY1B588JV9H/ — src/lean/NonlinearChoiDegreeD.lean#L339-L343

import Definitions.hex_64.hex_cb.Def_NonlinearChoiDegreeD_88JV9H

open NonlinearChoiDegreeD

theorem NonlinearChoiDegreeD.cubic_choi_multiplicity_sum (n : Int) :
    2 * (n * (n - 1)) + 2 * (n * (n + 1)) + n * (n - 1) + n * (n + 1) = 6 * n * n := by sorry
