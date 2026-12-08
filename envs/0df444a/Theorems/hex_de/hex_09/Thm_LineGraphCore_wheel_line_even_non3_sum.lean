-- Prove2me | Theorems.hex_de.hex_09.Thm_LineGraphCore_wheel_line_even_non3_sum
-- name    : LineGraphCore.wheel_line_even_non3_sum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T19:37:57.54316+00:00
-- url     : https://prove2.me/theorems/de09c0c5-d037-5a5d-bf99-b77905c21f58
-- title:
--   Wheel line even non3 sum: 6. Wheel line graphs L(W_{n+1}) (M = 2*n) period-6 multiplicity sums and chains
-- statement:
--   6. Wheel line graphs L(W_{n+1}) (M = 2*n) period-6 multiplicity sums and chains.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LineGraphCore.wheel_line_even_non3_sum` from `src/lean/LineGraphAdjacencyCore.lean` (`ARR-2026-7J8Y4Q5ZDH9S2VC6`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Line-Graph Adjacency Smith Normal Forms: Odd-Prime Sylvester Duality with Q(G) - 2 I_N, Exact F2-Rank Parity Law, Triangular and Rook Graph Classifica", AIRR.SCIENCE record ARR-2026-7J8Y4Q5ZDH9S2VC6, https://airr.science/papers/ARR-2026-7J8Y4Q5ZDH9S2VC6/ â€” src/lean/LineGraphAdjacencyCore.lean#L113-L116

theorem LineGraphCore.wheel_line_even_non3_sum (n : Nat) (hn : 4 ≤ n) :
    n + (n - 1) + 1 = 2 * n := by sorry
