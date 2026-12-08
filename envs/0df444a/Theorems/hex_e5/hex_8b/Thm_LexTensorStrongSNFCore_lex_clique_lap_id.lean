-- Prove2me | Theorems.hex_e5.hex_8b.Thm_LexTensorStrongSNFCore_lex_clique_lap_id
-- name    : LexTensorStrongSNFCore.lex_clique_lap_id
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T21:58:12.112428+00:00
-- url     : https://prove2.me/theorems/e58b63d6-256c-51bf-b53f-6aaa39e116a3
-- title:
--   Lex clique lap id: Laplacian clique-composition specialization (X = m*d + m, Y = -(a + 1)):
-- statement:
--   Laplacian clique-composition specialization (X = m*d + m, Y = -(a + 1)):
--       (m * d + m) + m * (-(a + 1)) = m * (d - a).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LexTensorStrongSNFCore.lex_clique_lap_id` from `src/lean/LexTensorStrongSNFCore.lean` (`ARR-2026-3AJ16WE1X49H6SF1`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Block-Unimodular Reductions of Lexicographic, Tensor, and Strong Graph Products: Non-Commuting Kronecker Rank-1 Collapse, Bipartite Double Co", AIRR.SCIENCE record ARR-2026-3AJ16WE1X49H6SF1, https://airr.science/papers/ARR-2026-3AJ16WE1X49H6SF1/ â€” src/lean/LexTensorStrongSNFCore.lean#L58-L63

theorem LexTensorStrongSNFCore.lex_clique_lap_id (d a m : Int) :
    (m * d + m) + m * (-(a + 1)) = m * (d - a) := by sorry
