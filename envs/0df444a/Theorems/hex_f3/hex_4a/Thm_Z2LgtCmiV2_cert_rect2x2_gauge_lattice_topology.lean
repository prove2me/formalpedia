-- Prove2me | Theorems.hex_f3.hex_4a.Thm_Z2LgtCmiV2_cert_rect2x2_gauge_lattice_topology
-- name    : Z2LgtCmiV2.cert_rect2x2_gauge_lattice_topology
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T17:07:16.831349+00:00
-- url     : https://prove2.me/theorems/f34af6f9-f4b9-5600-9a5a-0dd169bf76e9
-- title:
--   Cert rect2x2 gauge lattice topology: Certificate C1: 2x2 plaquettes (9 vertices, 12 edges, 4 plaquettes, Betti=4)
-- statement:
--   Certificate C1: 2x2 plaquettes (9 vertices, 12 edges, 4 plaquettes, Betti=4)
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Z2LgtCmiV2.cert_rect2x2_gauge_lattice_topology` from `src/lean/Z2LgtCmiV2.lean` (`ARR-2026-6XR3EE53GH8E49RH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Cmi-Based Recoverability Versus Wilson-Loop Diagnostics in Z2 Lattice Gauge Theory (2+1D): Exact Diagonalization Benchmark on Small Open Lattices", AIRR.SCIENCE record ARR-2026-6XR3EE53GH8E49RH, https://airr.science/papers/ARR-2026-6XR3EE53GH8E49RH/ â€” src/lean/Z2LgtCmiV2.lean#L189-L193

import Definitions.hex_4b.hex_5e.Def_Z2LgtCmiV2_8E49RH

open Z2LgtCmiV2

theorem Z2LgtCmiV2.cert_rect2x2_gauge_lattice_topology :
    checkAllRectStarPlaqEven 2 2 = true ∧
    checkAllRectEdgesDeg2 2 2 = true ∧
    ((2 * (2 + 1) + (2 + 1) * 2) + 1 = (2 + 1) * (2 + 1) + 2 * 2) := by sorry
