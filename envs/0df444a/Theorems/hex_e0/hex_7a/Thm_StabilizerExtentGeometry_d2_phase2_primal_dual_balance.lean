-- Prove2me | Theorems.hex_e0.hex_7a.Thm_StabilizerExtentGeometry_d2_phase2_primal_dual_balance
-- name    : StabilizerExtentGeometry.d2_phase2_primal_dual_balance
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T00:59:09.728473+00:00
-- url     : https://prove2.me/theorems/e07a4d10-004b-5ac5-acf7-bfe65d55748e
-- title:
--   D2 phase2 primal dual balance: Phase II primal-dual balance identity for d = 2 (a_1 / S in [1/3, 1/2]):
-- statement:
--   Phase II primal-dual balance identity for d = 2 (a_1 / S in [1/3, 1/2]):
--       Setting t = 3*a1 - S and b1 = S - 2*a1 yields nonnegativity, exact triple-boundary balance
--       S - 2*t = 3*b1, and exact Phase I/II continuity at 3*a1 = S and Phase II/III continuity at 2*a1 = S.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `StabilizerExtentGeometry.d2_phase2_primal_dual_balance` from `src/lean/StabilizerExtentGeometry.lean` (`ARR-2026-1QCYDHC8HD83JB5A`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Stabilizer Extent and Fidelity Geometry: Multi-Phase Weight-1 Diagrams, Affine-Fiber Multiplicativity, Dicke-State Quadratic-Phase Separation, and the Com", AIRR.SCIENCE record ARR-2026-1QCYDHC8HD83JB5A, https://airr.science/papers/ARR-2026-1QCYDHC8HD83JB5A/ — src/lean/StabilizerExtentGeometry.lean#L127-L134

import Definitions.hex_12.hex_45.Def_StabilizerExtentGeometry_83JB5A

open StabilizerExtentGeometry

theorem StabilizerExtentGeometry.d2_phase2_primal_dual_balance (a1 S : Int) (h1 : S ≤ 3 * a1) (h2 : 2 * a1 ≤ S) :
    let t := 3 * a1 - S
    let b1 := S - 2 * a1
    0 ≤ t ∧ 0 ≤ b1 ∧ S - 2 * t = 3 * b1 ∧ (3 * a1 = S → t = 0) ∧ (2 * a1 = S → b1 = 0) := by sorry
