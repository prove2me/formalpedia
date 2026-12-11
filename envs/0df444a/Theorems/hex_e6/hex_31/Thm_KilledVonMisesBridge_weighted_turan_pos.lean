-- Prove2me | Theorems.hex_e6.hex_31.Thm_KilledVonMisesBridge_weighted_turan_pos
-- name    : KilledVonMisesBridge.weighted_turan_pos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T12:04:47.376206+00:00
-- url     : https://prove2.me/theorems/e631cd88-1f36-5dd0-b21b-487bf1b0ada9
-- title:
--   Weighted turan pos: Theorem 1.2: Ordered-field positivity of the weighted Turan difference
-- statement:
--   Theorem 1.2: Ordered-field positivity of the weighted Turan difference.
--   Given `m >= 1`, `c > 0`, `u > 0`, and the calibrated Amos-Segura inequality
--   `v - u > (2 m + 1) c`, we have `deltaExpanded m u v c > 0`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `KilledVonMisesBridge.weighted_turan_pos` from `lean/KilledVonMisesBridge.lean` (`ARR-2026-1FPFA1TSMY9M3T9S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Ratio Monotonicity for a Killed von Mises Bridge: Exact Bridge Structure, Sharp TP2 Threshold, Certified Negative Couplings, Single-Bessel Reduction, and a Two-", AIRR.SCIENCE record ARR-2026-1FPFA1TSMY9M3T9S, https://airr.science/papers/ARR-2026-1FPFA1TSMY9M3T9S/ — lean/KilledVonMisesBridge.lean#L55-L84

import Definitions.hex_b1.hex_2a.Def_KilledVonMisesBridge_9M3T9S

open KilledVonMisesBridge

theorem KilledVonMisesBridge.weighted_turan_pos (m u v c : Rat)
    (hm : 1 ≤ m) (hu : 0 < u) (hc : 0 < c)
    (hamos : (2 * m + 1) * c < v - u) :
    0 < deltaExpanded m u v c := by sorry
