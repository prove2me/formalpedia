-- Prove2me | Theorems.hex_e0.hex_a6.Thm_ConvexBodyAffineGeometry_rogers_shephard_band_recurrence
-- name    : ConvexBodyAffineGeometry.rogers_shephard_band_recurrence
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:43:24.649346+00:00
-- url     : https://prove2.me/theorems/e0a625c9-f0aa-52c2-9675-f5163ad6876e
-- title:
--   Rogers shephard band recurrence: Theorem 4.1(b1): Exact two-term Rogers-Shephard iterated-pyramid recurrence
-- statement:
--   Theorem 4.1(b1): Exact two-term Rogers-Shephard iterated-pyramid recurrence
--       R_{n, k+1} + 2 * C(n + k, k) = 2 * R_{n, k} for all 0 <= k < n.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ConvexBodyAffineGeometry.rogers_shephard_band_recurrence` from `src/lean/ConvexBodyAffineGeometry.lean` (`ARR-2026-3TRW19RFPG9X3A1C`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Affine-Invariant Convex-Body Geometry: John-Frame Containment Deficits, l_p^d Mahler-Volume Stability, Iterated-Pyramid Rogers-Shephard Laws, Loomis-Whitn", AIRR.SCIENCE record ARR-2026-3TRW19RFPG9X3A1C, https://airr.science/papers/ARR-2026-3TRW19RFPG9X3A1C/ — src/lean/ConvexBodyAffineGeometry.lean#L500-L547

import Definitions.hex_82.hex_5d.Def_ConvexBodyAffineGeometry_9X3A1C

open ConvexBodyAffineGeometry

theorem ConvexBodyAffineGeometry.rogers_shephard_band_recurrence (n k : Nat) (hk : k < n) :
    rsBand n (k + 1) + 2 * choose (n + k) k = 2 * rsBand n k := by sorry
