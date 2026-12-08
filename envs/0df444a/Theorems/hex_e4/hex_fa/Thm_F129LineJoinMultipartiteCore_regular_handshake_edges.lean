-- Prove2me | Theorems.hex_e4.hex_fa.Thm_F129LineJoinMultipartiteCore_regular_handshake_edges
-- name    : F129LineJoinMultipartiteCore.regular_handshake_edges
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T20:18:54.979886+00:00
-- url     : https://prove2.me/theorems/e4fa1f00-cfc8-573c-b528-84dd0d7dec4e
-- title:
--   Regular handshake edges: 3. Regular graph handshake identity bounds edge count: 2 * m = n * k => n <= m when k >= 2
-- statement:
--   3. Regular graph handshake identity bounds edge count: 2 * m = n * k => n <= m when k >= 2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `F129LineJoinMultipartiteCore.regular_handshake_edges` from `src/lean/LineJoinMultipartiteSNFCore.lean` (`ARR-2026-6MRH4SSKR08KB8G3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral and Prime-Local Smith Normal Form Reductions of Complete Multipartite Graphs, r-Cones, Arbitrary Joins, and Line Graphs Across Adjacency, Laplacian, an", AIRR.SCIENCE record ARR-2026-6MRH4SSKR08KB8G3, https://airr.science/papers/ARR-2026-6MRH4SSKR08KB8G3/ â€” src/lean/LineJoinMultipartiteSNFCore.lean#L20-L24

theorem F129LineJoinMultipartiteCore.regular_handshake_edges (n k m : Nat) (h : 2 * m = n * k) (hk : 2 <= k) :
    n <= m := by sorry
