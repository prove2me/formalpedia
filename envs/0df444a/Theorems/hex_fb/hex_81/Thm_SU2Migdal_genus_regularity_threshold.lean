-- Prove2me | Theorems.hex_fb.hex_81.Thm_SU2Migdal_genus_regularity_threshold
-- name    : SU2Migdal.genus_regularity_threshold
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T14:08:52.450086+00:00
-- url     : https://prove2.me/theorems/fb8176fb-2061-575e-b950-9e861ac1d30f
-- title:
--   Genus regularity threshold: Theorem 7 (Genus-g Regularity Threshold Arithmetic):
-- statement:
--   Theorem 7 (Genus-g Regularity Threshold Arithmetic):
--       For every genus g >= 2, the derivative exponent 2(r - g + 1) satisfies
--       2(r - g + 1) < -1 iff r <= g - 2, and hits 0 at the critical order r = g - 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SU2Migdal.genus_regularity_threshold` from `artifacts/SU2MigdalCrossing.lean` (`ARR-2026-4H8JZ663XA9XCBMN`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Positive-Area Calculus, Exact Adjoint-Orbit Defect, Genus-g Regularity, and All-Spin Makeenko-Migdal Crossing Equations for the SU(2) Heat Kernel", AIRR.SCIENCE record ARR-2026-4H8JZ663XA9XCBMN, https://airr.science/papers/ARR-2026-4H8JZ663XA9XCBMN/ — artifacts/SU2MigdalCrossing.lean#L528-L534

import Definitions.hex_01.hex_18.Def_SU2MigdalCrossing_9XCBMN

open SU2Migdal SU2Migdal.GInt SU2Migdal.Mat2 SU2Migdal.IntMat2

theorem SU2Migdal.genus_regularity_threshold (g r : Nat) (hg : 2 ≤ g) :
    (2 * (r : Int) - 2 * (g : Int) + 2 < -1 ↔ r ≤ g - 2)
    ∧ (r = g - 1 → 2 * (r : Int) - 2 * (g : Int) + 2 = 0) := by sorry
