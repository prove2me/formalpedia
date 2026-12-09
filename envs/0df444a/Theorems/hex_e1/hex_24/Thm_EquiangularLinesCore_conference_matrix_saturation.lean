-- Prove2me | Theorems.hex_e1.hex_24.Thm_EquiangularLinesCore_conference_matrix_saturation
-- name    : EquiangularLinesCore.conference_matrix_saturation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T02:32:04.493254+00:00
-- url     : https://prove2.me/theorems/e12430af-fb8c-5423-bfda-901bd11684bd
-- title:
--   Conference matrix saturation: Theorem 4 (Universal Symmetric Conference-Matrix Relative-Bound Saturation):
-- statement:
--   Theorem 4 (Universal Symmetric Conference-Matrix Relative-Bound Saturation):
--       For EVERY dimension d : Int, at angle alpha = 1 / sqrt(2d - 1) (so q^2 = 2d - 1),
--       the relative bound attains n = 2d identically in cleared-denominator form:
--         (2 * d) * ((2 * d - 1) - d) = d * ((2 * d - 1) - 1)!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `EquiangularLinesCore.conference_matrix_saturation` from `lean/EquiangularLinesCore.lean` (`ARR-2026-5F2W1TC6ZK93CSAG`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact-Rational Fixed-Angle Equiangular Line Bounds, Odd-q Compression Barriers, and Semidefinite Dual Certificates in Dimensions 18-23", AIRR.SCIENCE record ARR-2026-5F2W1TC6ZK93CSAG, https://airr.science/papers/ARR-2026-5F2W1TC6ZK93CSAG/ (DOI: 10.5281/zenodo.24652431) â€” lean/EquiangularLinesCore.lean#L75-L87

theorem EquiangularLinesCore.conference_matrix_saturation (d : Int) :
    (2 * d) * ((2 * d - 1) - d) = d * ((2 * d - 1) - 1) := by sorry
