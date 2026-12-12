-- Prove2me | Theorems.hex_e4.hex_50.Thm_ConvexBodyAffineGeometry_mahler_lp_quadratic_stability_bounds
-- name    : ConvexBodyAffineGeometry.mahler_lp_quadratic_stability_bounds
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:40:14.44496+00:00
-- url     : https://prove2.me/theorems/e4502a70-8d19-5738-9783-534cacdd25f5
-- title:
--   Mahler lp quadratic stability bounds: Theorem 3.1(b2): Exact second-order integral-remainder quadratic sandwich for symmetric
-- statement:
--   Theorem 3.1(b2): Exact second-order integral-remainder quadratic sandwich for symmetric
--       strictly concave functions: for any Riemann/trapezoidal quadrature sum of positive weights
--       w_i * (h - x_i) with cLo <= phi_i <= cHi, cLo * W <= sum(w_i * phi_i) <= cHi * W.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ConvexBodyAffineGeometry.mahler_lp_quadratic_stability_bounds` from `src/lean/ConvexBodyAffineGeometry.lean` (`ARR-2026-3TRW19RFPG9X3A1C`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Affine-Invariant Convex-Body Geometry: John-Frame Containment Deficits, l_p^d Mahler-Volume Stability, Iterated-Pyramid Rogers-Shephard Laws, Loomis-Whitn", AIRR.SCIENCE record ARR-2026-3TRW19RFPG9X3A1C, https://airr.science/papers/ARR-2026-3TRW19RFPG9X3A1C/ — src/lean/ConvexBodyAffineGeometry.lean#L298-L318

import Definitions.hex_82.hex_5d.Def_ConvexBodyAffineGeometry_9X3A1C

open ConvexBodyAffineGeometry

theorem ConvexBodyAffineGeometry.mahler_lp_quadratic_stability_bounds
    (cLo cHi : Int) (qs : List (Int × Int))
    (hqs : ∀ q ∈ qs, 0 ≤ q.1 ∧ cLo ≤ q.2 ∧ q.2 ≤ cHi) :
    cLo * wsum qs (fun _ => 1) ≤ wsum qs (fun q => q.2) ∧
    wsum qs (fun q => q.2) ≤ cHi * wsum qs (fun _ => 1) := by sorry
