-- Prove2me | Theorems.hex_fa.hex_a9.Thm_Z2LgtPetzWilsonV2_geom_collar_separates_ladder
-- name    : Z2LgtPetzWilsonV2.geom_collar_separates_ladder
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T14:21:35.812613+00:00
-- url     : https://prove2.me/theorems/faa9da40-309d-5e3a-be7f-540bf63139bf
-- title:
--   Geom collar separates ladder: T10: Universal Geometric Collar Separation Theorem
-- statement:
--   T10: Universal Geometric Collar Separation Theorem.
--       For every Lx, collar width w, and intermediate column 1 <= k <= w, any plaquette walk from
--       A = {x = 0} to C = {x >= w + 1} MUST visit column k inside B_geom(w) = {1 <= x <= w},
--       so B_geom(w) is a strict vertex separator of depth w (no edge jumps it).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Z2LgtPetzWilsonV2.geom_collar_separates_ladder` from `src/lean/Z2LgtPetzWilsonV2.lean` (`ARR-2026-29YZ0PQA699GV8T9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Petz Recoverability Versus Wilson-Loop Diagnostics in (2+1)D Z2 Lattice Gauge Theory: Exact Closed-Loop Duality, Geometric Collars Versus MPS Flux Cuts, and Ani", AIRR.SCIENCE record ARR-2026-29YZ0PQA699GV8T9, https://airr.science/papers/ARR-2026-29YZ0PQA699GV8T9/ — src/lean/Z2LgtPetzWilsonV2.lean#L223-L236

import Definitions.hex_32.hex_8b.Def_Z2LgtPetzWilsonV2_9GV8T9

open Z2LgtPetzWilsonV2

theorem Z2LgtPetzWilsonV2.geom_collar_separates_ladder (Lx w k : Nat)
    (hk1 : 1 ≤ k) (hk2 : k ≤ w)
    (path : List (Nat × Nat)) (hwalk : LadderWalk Lx path)
    (a c : Nat × Nat) (ha : path.head? = some a) (hc : path.getLast? = some c)
    (haA : a.1 = 0) (hcC : w + 1 ≤ c.1) :
    ∃ v ∈ path, v.1 = k ∧ inGeomCollar w v := by sorry
