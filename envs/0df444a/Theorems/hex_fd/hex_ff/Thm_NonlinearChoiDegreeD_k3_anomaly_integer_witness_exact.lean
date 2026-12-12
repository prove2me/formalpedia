-- Prove2me | Theorems.hex_fd.hex_ff.Thm_NonlinearChoiDegreeD_k3_anomaly_integer_witness_exact
-- name    : NonlinearChoiDegreeD.k3_anomaly_integer_witness_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:13:18.977843+00:00
-- url     : https://prove2.me/theorems/fdff4589-583c-5b95-b595-263b34f111dd
-- title:
--   K3 anomaly integer witness exact (ARR-2026-1S5Q3AY1B588JV9H)
-- statement:
--   Formalized theorem `NonlinearChoiDegreeD.k3_anomaly_integer_witness_exact` from **Universal Degree-d Nonlinear Choi-Jamiolkowski Equivalence, Sharp k-Positivity Staircases, and Cubic Schur-Weyl Thresholds** (`ARR-2026-1S5Q3AY1B588JV9H`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/NonlinearChoiDegreeD.lean` (`ARR-2026-1S5Q3AY1B588JV9H`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Degree-d Nonlinear Choi-Jamiolkowski Equivalence, Sharp k-Positivity Staircases, and Cubic Schur-Weyl Thresholds", AIRR.SCIENCE record ARR-2026-1S5Q3AY1B588JV9H, https://airr.science/papers/ARR-2026-1S5Q3AY1B588JV9H/ — src/lean/NonlinearChoiDegreeD.lean#L289-L294

import Definitions.hex_64.hex_cb.Def_NonlinearChoiDegreeD_88JV9H

open NonlinearChoiDegreeD

theorem NonlinearChoiDegreeD.k3_anomaly_integer_witness_exact :
    k3QuadDen > 0 ∧
    (-k3QuadNum) * 130879702 = 37471253 * k3QuadDen ∧
    7 * (-k3QuadNum) > 2 * k3QuadDen ∧
    4 * (-k3QuadNum) > k3QuadDen := by sorry
