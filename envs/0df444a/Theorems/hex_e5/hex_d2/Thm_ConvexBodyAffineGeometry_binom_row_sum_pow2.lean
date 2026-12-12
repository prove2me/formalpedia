-- Prove2me | Theorems.hex_e5.hex_d2.Thm_ConvexBodyAffineGeometry_binom_row_sum_pow2
-- name    : ConvexBodyAffineGeometry.binom_row_sum_pow2
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:43:13.209933+00:00
-- url     : https://prove2.me/theorems/e5d299df-d75a-5e33-bb40-89f6c22c484f
-- title:
--   Binom row sum pow2: Theorem 4.1(a2): Genuine structural Nat induction proving sum_{r=0}^n C(n, r) = 2^n
-- statement:
--   Theorem 4.1(a2): Genuine structural Nat induction proving sum_{r=0}^n C(n, r) = 2^n.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ConvexBodyAffineGeometry.binom_row_sum_pow2` from `src/lean/ConvexBodyAffineGeometry.lean` (`ARR-2026-3TRW19RFPG9X3A1C`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Affine-Invariant Convex-Body Geometry: John-Frame Containment Deficits, l_p^d Mahler-Volume Stability, Iterated-Pyramid Rogers-Shephard Laws, Loomis-Whitn", AIRR.SCIENCE record ARR-2026-3TRW19RFPG9X3A1C, https://airr.science/papers/ARR-2026-3TRW19RFPG9X3A1C/ — src/lean/ConvexBodyAffineGeometry.lean#L428-L438

import Definitions.hex_82.hex_5d.Def_ConvexBodyAffineGeometry_9X3A1C

open ConvexBodyAffineGeometry

theorem ConvexBodyAffineGeometry.binom_row_sum_pow2 : ∀ n : Nat, binomPrefix n n = 2 ^ n := by sorry
