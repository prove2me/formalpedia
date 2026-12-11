-- Prove2me | Theorems.hex_eb.hex_c4.Thm_Z2LgtPetzWilsonV2_mps_row_snake_buffer_fails_separation
-- name    : Z2LgtPetzWilsonV2.mps_row_snake_buffer_fails_separation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T14:20:32.572762+00:00
-- url     : https://prove2.me/theorems/ebc4a332-b27f-53d1-91d0-b6ea5c71b721
-- title:
--   Mps row snake buffer fails separation: T12: Contiguous 1D Row-Snake MPS Buffer Failure for ALL |B| <= 2*Lx - 4
-- statement:
--   T12: Contiguous 1D Row-Snake MPS Buffer Failure for ALL |B| <= 2*Lx - 4.
--       For every Lx >= 4, with A = {(0,0),(1,0)} (indices 0,1) and ANY contiguous buffer
--       B_MPS(b) of size 1 <= b <= 2*Lx - 4, the plaquette (0,0) in A and (0,1) in C
--       (index 2*Lx - 1 >= 2 + b) remain DIRECTLY ADJACENT by a vertical edge!
--       Thus row-snake contiguous buffers NEVER separate A from C until b >= 2*Lx - 3.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Z2LgtPetzWilsonV2.mps_row_snake_buffer_fails_separation` from `src/lean/Z2LgtPetzWilsonV2.lean` (`ARR-2026-29YZ0PQA699GV8T9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Petz Recoverability Versus Wilson-Loop Diagnostics in (2+1)D Z2 Lattice Gauge Theory: Exact Closed-Loop Duality, Geometric Collars Versus MPS Flux Cuts, and Ani", AIRR.SCIENCE record ARR-2026-29YZ0PQA699GV8T9, https://airr.science/papers/ARR-2026-29YZ0PQA699GV8T9/ — src/lean/Z2LgtPetzWilsonV2.lean#L260-L273

import Definitions.hex_32.hex_8b.Def_Z2LgtPetzWilsonV2_9GV8T9

open Z2LgtPetzWilsonV2

theorem Z2LgtPetzWilsonV2.mps_row_snake_buffer_fails_separation (Lx b : Nat) (hL : 4 ≤ Lx) (hb : b + 3 ≤ 2 * Lx) :
    let a : Nat × Nat := (0, 0)
    let c : Nat × Nat := (0, 1)
    mpsRowSnakeIndex Lx a < 2 ∧
    2 + b ≤ mpsRowSnakeIndex Lx c ∧
    ladderAdj Lx a c := by sorry
