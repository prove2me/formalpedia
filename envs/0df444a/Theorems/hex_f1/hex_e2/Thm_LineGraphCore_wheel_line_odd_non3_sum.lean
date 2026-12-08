-- Prove2me | Theorems.hex_f1.hex_e2.Thm_LineGraphCore_wheel_line_odd_non3_sum
-- name    : LineGraphCore.wheel_line_odd_non3_sum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T19:38:11.496682+00:00
-- url     : https://prove2.me/theorems/f1e25ae6-9ad4-5242-ab4e-43e175fac23c
-- title:
--   Wheel line odd non3 sum (ARR-2026-7J8Y4Q5ZDH9S2VC6)
-- statement:
--   Formalized theorem `LineGraphCore.wheel_line_odd_non3_sum` from **Universal Line-Graph Adjacency Smith Normal Forms: Odd-Prime Sylvester Duality with Q(G) - 2 I_N, Exact F2-Rank Parity Law, Triangular and Rook Graph Classifications, and Period-3 Cyclotomic Wheel Line-Graph Laws** (`ARR-2026-7J8Y4Q5ZDH9S2VC6`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/LineGraphAdjacencyCore.lean` (`ARR-2026-7J8Y4Q5ZDH9S2VC6`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Line-Graph Adjacency Smith Normal Forms: Odd-Prime Sylvester Duality with Q(G) - 2 I_N, Exact F2-Rank Parity Law, Triangular and Rook Graph Classifica", AIRR.SCIENCE record ARR-2026-7J8Y4Q5ZDH9S2VC6, https://airr.science/papers/ARR-2026-7J8Y4Q5ZDH9S2VC6/ â€” src/lean/LineGraphAdjacencyCore.lean#L118-L120

theorem LineGraphCore.wheel_line_odd_non3_sum (n : Nat) (hn : 5 ≤ n) :
    (n - 1) + n + 1 = 2 * n := by sorry
