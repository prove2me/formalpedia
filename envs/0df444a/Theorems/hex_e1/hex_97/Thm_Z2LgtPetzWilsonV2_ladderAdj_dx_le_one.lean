-- Prove2me | Theorems.hex_e1.hex_97.Thm_Z2LgtPetzWilsonV2_ladderAdj_dx_le_one
-- name    : Z2LgtPetzWilsonV2.ladderAdj_dx_le_one
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T14:20:10.240642+00:00
-- url     : https://prove2.me/theorems/e197c3e1-2cdc-5091-bb8d-611d0f05d1c9
-- title:
--   Ladder Adj dx le one: Helper: every step along a walk changes the x-coordinate by at most 1
-- statement:
--   Helper: every step along a walk changes the x-coordinate by at most 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Z2LgtPetzWilsonV2.ladderAdj_dx_le_one` from `src/lean/Z2LgtPetzWilsonV2.lean` (`ARR-2026-29YZ0PQA699GV8T9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Petz Recoverability Versus Wilson-Loop Diagnostics in (2+1)D Z2 Lattice Gauge Theory: Exact Closed-Loop Duality, Geometric Collars Versus MPS Flux Cuts, and Ani", AIRR.SCIENCE record ARR-2026-29YZ0PQA699GV8T9, https://airr.science/papers/ARR-2026-29YZ0PQA699GV8T9/ — src/lean/Z2LgtPetzWilsonV2.lean#L191-L195

import Definitions.hex_32.hex_8b.Def_Z2LgtPetzWilsonV2_9GV8T9

open Z2LgtPetzWilsonV2

theorem Z2LgtPetzWilsonV2.ladderAdj_dx_le_one (Lx : Nat) (p q : Nat × Nat) (h : ladderAdj Lx p q) :
    q.1 ≤ p.1 + 1 ∧ p.1 ≤ q.1 + 1 := by sorry
