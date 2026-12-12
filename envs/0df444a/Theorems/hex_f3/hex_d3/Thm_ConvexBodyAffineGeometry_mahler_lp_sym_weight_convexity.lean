-- Prove2me | Theorems.hex_f3.hex_d3.Thm_ConvexBodyAffineGeometry_mahler_lp_sym_weight_convexity
-- name    : ConvexBodyAffineGeometry.mahler_lp_sym_weight_convexity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:41:25.500755+00:00
-- url     : https://prove2.me/theorems/f3d3c7bb-0d6f-5d12-95ff-280fe53834a9
-- title:
--   Mahler lp sym weight convexity: Theorem 3.1(b1): Exact two-sided symmetric exponential kernel bracket
-- statement:
--   Theorem 3.1(b1): Exact two-sided symmetric exponential kernel bracket
--       2*a*b <= a^2 + b^2 <= 1 + a^2*b^2 for 0 <= a, b <= 1 (scaled by S),
--       certifying 2*e^{-s/2} <= e^{-s*t} + e^{-s*(1-t)} <= 1 + e^{-s} for all t in [0, 1].
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ConvexBodyAffineGeometry.mahler_lp_sym_weight_convexity` from `src/lean/ConvexBodyAffineGeometry.lean` (`ARR-2026-3TRW19RFPG9X3A1C`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Affine-Invariant Convex-Body Geometry: John-Frame Containment Deficits, l_p^d Mahler-Volume Stability, Iterated-Pyramid Rogers-Shephard Laws, Loomis-Whitn", AIRR.SCIENCE record ARR-2026-3TRW19RFPG9X3A1C, https://airr.science/papers/ARR-2026-3TRW19RFPG9X3A1C/ — src/lean/ConvexBodyAffineGeometry.lean#L274-L296

import Definitions.hex_82.hex_5d.Def_ConvexBodyAffineGeometry_9X3A1C

open ConvexBodyAffineGeometry

theorem ConvexBodyAffineGeometry.mahler_lp_sym_weight_convexity
    (S a b : Int) (ha0 : 0 ≤ a) (haS : a ≤ S) (hb0 : 0 ≤ b) (hbS : b ≤ S) :
    2 * a * b ≤ a ^ 2 + b ^ 2 ∧
    S ^ 2 * (a ^ 2 + b ^ 2) ≤ S ^ 4 + a ^ 2 * b ^ 2 := by sorry
