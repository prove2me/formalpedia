-- Prove2me | Theorems.hex_f2.hex_bf.Thm_PathJoinMonoid_T10_M13_entry_bound
-- name    : PathJoinMonoid.T10_M13_entry_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:27:06.536112+00:00
-- url     : https://prove2.me/theorems/f2bf76cc-cf84-5d68-b97d-0bb63a6ea699
-- title:
--   T10 M13 entry bound: T10: Universal adjacency-determinant bound on M_13: |(X).a| <= 1 for every X in M_13
-- statement:
--   T10: Universal adjacency-determinant bound on M_13: |(X).a| <= 1 for every X in M_13.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `PathJoinMonoid.T10_M13_entry_bound` from `src/lean/PathJoinMonoidCert.lean` (`ARR-2026-37R6F4Q2RY8Z6TNR`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Tree Collapse, Complete 13-Element Green's Eggbox Structure, and Exact Cycle-Escape Laws for 1-Joined Graph Adjacency Determinants", AIRR.SCIENCE record ARR-2026-37R6F4Q2RY8Z6TNR, https://airr.science/papers/ARR-2026-37R6F4Q2RY8Z6TNR/ (DOI: 10.5281/zenodo.24641996) — src/lean/PathJoinMonoidCert.lean#L154-L157

import Definitions.hex_96.hex_d3.Def_PathJoinMonoidCert_8Z6TNR

open PathJoinMonoid

theorem PathJoinMonoid.T10_M13_entry_bound :
    M13.all (fun x => intEq x.a (-1) || intEq x.a 0 || intEq x.a 1) = true := by sorry
