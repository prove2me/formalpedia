-- Prove2me | Theorems.hex_ec.hex_1a.Thm_LexTensorStrongSNFCore_lex_star_adj_det
-- name    : LexTensorStrongSNFCore.lex_star_adj_det
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T21:58:24.444654+00:00
-- url     : https://prove2.me/theorems/ec1ad134-4202-5f3a-a7b2-00fd3d98e734
-- title:
--   Lex star adj det: Adjacency star-composition 2x2 determinant identity:
-- statement:
--   Adjacency star-composition 2x2 determinant identity:
--       a * a - (a + 1) * (a + 1) = -(2 * a + 1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LexTensorStrongSNFCore.lex_star_adj_det` from `src/lean/LexTensorStrongSNFCore.lean` (`ARR-2026-3AJ16WE1X49H6SF1`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Block-Unimodular Reductions of Lexicographic, Tensor, and Strong Graph Products: Non-Commuting Kronecker Rank-1 Collapse, Bipartite Double Co", AIRR.SCIENCE record ARR-2026-3AJ16WE1X49H6SF1, https://airr.science/papers/ARR-2026-3AJ16WE1X49H6SF1/ â€” src/lean/LexTensorStrongSNFCore.lean#L72-L77

theorem LexTensorStrongSNFCore.lex_star_adj_det (a : Int) :
    a * a - (a + 1) * (a + 1) = -(2 * a + 1) := by sorry
