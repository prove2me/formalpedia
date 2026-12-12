-- Prove2me | Theorems.hex_ec.hex_93.Thm_ConvexBodyAffineGeometry_rogers_shephard_cone_k1_exact
-- name    : ConvexBodyAffineGeometry.rogers_shephard_cone_k1_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:43:36.969571+00:00
-- url     : https://prove2.me/theorems/ec93c1a8-c520-5ad0-99ec-f00e278d810e
-- title:
--   Rogers shephard cone k1 exact: Theorem 4.1(c): Exact base-independent single-pyramid Rogers-Shephard law R_{d+1, 1} = 2^{d+2} - 2
-- statement:
--   Theorem 4.1(c): Exact base-independent single-pyramid Rogers-Shephard law R_{d+1, 1} = 2^{d+2} - 2
--       for every centrally symmetric base K in R^d (d >= 0).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ConvexBodyAffineGeometry.rogers_shephard_cone_k1_exact` from `src/lean/ConvexBodyAffineGeometry.lean` (`ARR-2026-3TRW19RFPG9X3A1C`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Affine-Invariant Convex-Body Geometry: John-Frame Containment Deficits, l_p^d Mahler-Volume Stability, Iterated-Pyramid Rogers-Shephard Laws, Loomis-Whitn", AIRR.SCIENCE record ARR-2026-3TRW19RFPG9X3A1C, https://airr.science/papers/ARR-2026-3TRW19RFPG9X3A1C/ — src/lean/ConvexBodyAffineGeometry.lean#L621-L633

import Definitions.hex_82.hex_5d.Def_ConvexBodyAffineGeometry_9X3A1C

open ConvexBodyAffineGeometry

theorem ConvexBodyAffineGeometry.rogers_shephard_cone_k1_exact (d : Nat) :
    rsBand (d + 1) 1 + 2 = 2 ^ (d + 2) := by sorry
