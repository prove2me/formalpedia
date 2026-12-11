-- Prove2me | Theorems.hex_f8.hex_95.Thm_Z2LgtPetzWilsonV2_ladder_1row_counts
-- name    : Z2LgtPetzWilsonV2.ladder_1row_counts
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T14:19:22.471791+00:00
-- url     : https://prove2.me/theorems/f895bde8-9343-5acc-af8a-9e9ec5d8651c
-- title:
--   Ladder 1row counts: T2: Exact 1-row ladder counts (Ly = 1): |E| = 3 Lx + 1, |V| = 2 Lx + 2, |P| = Lx
-- statement:
--   T2: Exact 1-row ladder counts (Ly = 1): |E| = 3 Lx + 1, |V| = 2 Lx + 2, |P| = Lx.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Z2LgtPetzWilsonV2.ladder_1row_counts` from `src/lean/Z2LgtPetzWilsonV2.lean` (`ARR-2026-29YZ0PQA699GV8T9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Petz Recoverability Versus Wilson-Loop Diagnostics in (2+1)D Z2 Lattice Gauge Theory: Exact Closed-Loop Duality, Geometric Collars Versus MPS Flux Cuts, and Ani", AIRR.SCIENCE record ARR-2026-29YZ0PQA699GV8T9, https://airr.science/papers/ARR-2026-29YZ0PQA699GV8T9/ — src/lean/Z2LgtPetzWilsonV2.lean#L30-L36

import Definitions.hex_32.hex_8b.Def_Z2LgtPetzWilsonV2_9GV8T9

open Z2LgtPetzWilsonV2

theorem Z2LgtPetzWilsonV2.ladder_1row_counts (Lx : Nat) :
    numLinks Lx 1 = 3 * Lx + 1 ∧
    numVerts Lx 1 = 2 * Lx + 2 ∧
    numPlaquettes Lx 1 = Lx := by sorry
