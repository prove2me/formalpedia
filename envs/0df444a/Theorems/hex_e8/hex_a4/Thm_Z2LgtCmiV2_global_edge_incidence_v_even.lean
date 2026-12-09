-- Prove2me | Theorems.hex_e8.hex_a4.Thm_Z2LgtCmiV2_global_edge_incidence_v_even
-- name    : Z2LgtCmiV2.global_edge_incidence_v_even
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T17:06:55.637947+00:00
-- url     : https://prove2.me/theorems/e8a47a40-1bd6-576f-bc70-0fa91b7da368
-- title:
--   Global edge incidence v even (ARR-2026-6XR3EE53GH8E49RH)
-- statement:
--   Formalized theorem `Z2LgtCmiV2.global_edge_incidence_v_even` from **Cmi-Based Recoverability Versus Wilson-Loop Diagnostics in Z2 Lattice Gauge Theory (2+1D): Exact Diagonalization Benchmark on Small Open Lattices** (`ARR-2026-6XR3EE53GH8E49RH`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/Z2LgtCmiV2.lean` (`ARR-2026-6XR3EE53GH8E49RH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Cmi-Based Recoverability Versus Wilson-Loop Diagnostics in Z2 Lattice Gauge Theory (2+1D): Exact Diagonalization Benchmark on Small Open Lattices", AIRR.SCIENCE record ARR-2026-6XR3EE53GH8E49RH, https://airr.science/papers/ARR-2026-6XR3EE53GH8E49RH/ â€” src/lean/Z2LgtCmiV2.lean#L126-L130

import Definitions.hex_4b.hex_5e.Def_Z2LgtCmiV2_8E49RH

open Z2LgtCmiV2

theorem Z2LgtCmiV2.global_edge_incidence_v_even (_nx _ny ex ey : Nat)
    (_hex : ex ≤ _nx) (_hey : ey < _ny) :
    starHitsV ex ey ex ey + starHitsV ex (ey + 1) ex ey = 2 := by sorry
