-- Prove2me | Theorems.hex_f8.hex_c2.Thm_StabilizerExtentGeometry_signedSum_bound_of_odd_parity
-- name    : StabilizerExtentGeometry.signedSum_bound_of_odd_parity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T01:01:21.466899+00:00
-- url     : https://prove2.me/theorems/f8c22e2a-d15c-5bb4-aab4-403b922c8d97
-- title:
--   Signed Sum bound of odd parity: Any list of 16 signs in {+1, -1} with product -1 (odd number of -1s) satisfies Z^2 <= 196 < 200
-- statement:
--   Any list of 16 signs in {+1, -1} with product -1 (odd number of -1s) satisfies Z^2 <= 196 < 200.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `StabilizerExtentGeometry.signedSum_bound_of_odd_parity` from `src/lean/StabilizerExtentGeometry.lean` (`ARR-2026-1QCYDHC8HD83JB5A`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Stabilizer Extent and Fidelity Geometry: Multi-Phase Weight-1 Diagrams, Affine-Fiber Multiplicativity, Dicke-State Quadratic-Phase Separation, and the Com", AIRR.SCIENCE record ARR-2026-1QCYDHC8HD83JB5A, https://airr.science/papers/ARR-2026-1QCYDHC8HD83JB5A/ — src/lean/StabilizerExtentGeometry.lean#L355-L409

import Definitions.hex_12.hex_45.Def_StabilizerExtentGeometry_83JB5A

open StabilizerExtentGeometry

theorem StabilizerExtentGeometry.signedSum_bound_of_odd_parity :
    ∀ xs : List Bool, xs.length = 16 → xorList xs = true →
      signedSum xs * signedSum xs ≤ 196 := by sorry
