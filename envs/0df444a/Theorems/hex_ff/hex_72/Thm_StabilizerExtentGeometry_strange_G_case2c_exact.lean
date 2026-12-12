-- Prove2me | Theorems.hex_ff.hex_72.Thm_StabilizerExtentGeometry_strange_G_case2c_exact
-- name    : StabilizerExtentGeometry.strange_G_case2c_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T01:01:51.451324+00:00
-- url     : https://prove2.me/theorems/ff72cfcd-348f-52a6-82f7-26ac2fdb5e33
-- title:
--   Strange G case2c exact: Inductive Scaling Law 3 (Case 2c of Theorem 5.1):
-- statement:
--   Inductive Scaling Law 3 (Case 2c of Theorem 5.1):
--       (1/6) g(n-1, k) + (1/2) g(n-1, k-2) = g(n, k), cleared by 6^n as
--       G(n-1, k) + 3 * G(n-1, k-2) = G(n, k) for ALL n >= 2 and 2 <= k <= 2*(n - 1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `StabilizerExtentGeometry.strange_G_case2c_exact` from `src/lean/StabilizerExtentGeometry.lean` (`ARR-2026-1QCYDHC8HD83JB5A`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Stabilizer Extent and Fidelity Geometry: Multi-Phase Weight-1 Diagrams, Affine-Fiber Multiplicativity, Dicke-State Quadratic-Phase Separation, and the Com", AIRR.SCIENCE record ARR-2026-1QCYDHC8HD83JB5A, https://airr.science/papers/ARR-2026-1QCYDHC8HD83JB5A/ — src/lean/StabilizerExtentGeometry.lean#L475-L482

import Definitions.hex_12.hex_45.Def_StabilizerExtentGeometry_83JB5A

open StabilizerExtentGeometry

theorem StabilizerExtentGeometry.strange_G_case2c_exact (n k : Nat) (hn : 2 ≤ n) (hk1 : 2 ≤ k) (hk2 : k ≤ 2 * (n - 1)) :
    G_strange (n - 1) k + 3 * G_strange (n - 1) (k - 2) = G_strange n k := by sorry
