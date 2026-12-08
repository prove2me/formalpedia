-- Prove2me | Theorems.hex_df.hex_47.Thm_LineGraphCore_line_f2_rank_odd
-- name    : LineGraphCore.line_f2_rank_odd
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T19:26:51.73666+00:00
-- url     : https://prove2.me/theorems/df470912-4294-5189-be4f-115a33eb962a
-- title:
--   Line f2 rank odd: 1. Universal F_2-rank parity formula for A(L(G)):
-- statement:
--   1. Universal F_2-rank parity formula for A(L(G)):
--       2 * ((N - 1) / 2) equals N - 1 when N is odd, and N - 2 when N >= 2 is even.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LineGraphCore.line_f2_rank_odd` from `src/lean/LineGraphAdjacencyCore.lean` (`ARR-2026-7J8Y4Q5ZDH9S2VC6`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Line-Graph Adjacency Smith Normal Forms: Odd-Prime Sylvester Duality with Q(G) - 2 I_N, Exact F2-Rank Parity Law, Triangular and Rook Graph Classifica", AIRR.SCIENCE record ARR-2026-7J8Y4Q5ZDH9S2VC6, https://airr.science/papers/ARR-2026-7J8Y4Q5ZDH9S2VC6/ â€” src/lean/LineGraphAdjacencyCore.lean#L15-L19

theorem LineGraphCore.line_f2_rank_odd (k : Nat) :
    2 * ((2 * k + 1 - 1) / 2) = 2 * k := by sorry
