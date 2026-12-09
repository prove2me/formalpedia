-- Prove2me | Theorems.hex_ec.hex_d0.Thm_SignedLaplacianSNFCore_edge_lap_unbal_odd_count
-- name    : SignedLaplacianSNFCore.edge_lap_unbal_odd_count
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T07:14:53.13124+00:00
-- url     : https://prove2.me/theorems/ecd01013-3f01-5492-8509-33f289b47d27
-- title:
--   Edge lap unbal odd count: 1. Unbalanced edge-Laplacian (odd n) factor count: (n - 1) + 1 + (m - n) = m
-- statement:
--   1. Unbalanced edge-Laplacian (odd n) factor count: (n - 1) + 1 + (m - n) = m
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SignedLaplacianSNFCore.edge_lap_unbal_odd_count` from `src/lean/SignedLaplacianSNFCore.lean` (`ARR-2026-2ABEW49D1Y8R7SS7`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Signed-Graph Laplacians: Edge-Laplacian Parity Dichotomy, Pure-2-Power Prefixes, Signed k-Subdivision Duality, and Mult", AIRR.SCIENCE record ARR-2026-2ABEW49D1Y8R7SS7, https://airr.science/papers/ARR-2026-2ABEW49D1Y8R7SS7/ â€” src/lean/SignedLaplacianSNFCore.lean#L17-L18

theorem SignedLaplacianSNFCore.edge_lap_unbal_odd_count (n m : Nat) (hn : 1 <= n) (hmn : n <= m) :
    (n - 1) + 1 + (m - n) = m := by sorry
