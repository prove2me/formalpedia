-- Prove2me | Theorems.hex_de.hex_ba.Thm_PathJoinMonoid_T05_det_multiplicative
-- name    : PathJoinMonoid.T05_det_multiplicative
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:26:22.931437+00:00
-- url     : https://prove2.me/theorems/deba0bb9-b159-587f-83bf-c7550497cad2
-- title:
--   T05 det multiplicative: T05: Multiplicativity of 2x2 integer determinant: det(X Y) = det(X) det(Y)
-- statement:
--   T05: Multiplicativity of 2x2 integer determinant: det(X Y) = det(X) det(Y).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `PathJoinMonoid.T05_det_multiplicative` from `src/lean/PathJoinMonoidCert.lean` (`ARR-2026-37R6F4Q2RY8Z6TNR`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Tree Collapse, Complete 13-Element Green's Eggbox Structure, and Exact Cycle-Escape Laws for 1-Joined Graph Adjacency Determinants", AIRR.SCIENCE record ARR-2026-37R6F4Q2RY8Z6TNR, https://airr.science/papers/ARR-2026-37R6F4Q2RY8Z6TNR/ (DOI: 10.5281/zenodo.24641996) — src/lean/PathJoinMonoidCert.lean#L105-L126

import Definitions.hex_96.hex_d3.Def_PathJoinMonoidCert_8Z6TNR

open PathJoinMonoid

theorem PathJoinMonoid.T05_det_multiplicative (x y : Mat2) : det (mul x y) = det x * det y := by sorry
