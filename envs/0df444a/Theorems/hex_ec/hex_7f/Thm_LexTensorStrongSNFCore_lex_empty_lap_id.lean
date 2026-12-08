-- Prove2me | Theorems.hex_ec.hex_7f.Thm_LexTensorStrongSNFCore_lex_empty_lap_id
-- name    : LexTensorStrongSNFCore.lex_empty_lap_id
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T21:58:06.212944+00:00
-- url     : https://prove2.me/theorems/ec7fde66-2a9a-5db4-a717-c173828bbd09
-- title:
--   Lex empty lap id: Laplacian empty-composition specialization (X = m*d, Y = -a):
-- statement:
--   Laplacian empty-composition specialization (X = m*d, Y = -a):
--       m * d + m * (-a) = m * (d - a).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LexTensorStrongSNFCore.lex_empty_lap_id` from `src/lean/LexTensorStrongSNFCore.lean` (`ARR-2026-3AJ16WE1X49H6SF1`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Block-Unimodular Reductions of Lexicographic, Tensor, and Strong Graph Products: Non-Commuting Kronecker Rank-1 Collapse, Bipartite Double Co", AIRR.SCIENCE record ARR-2026-3AJ16WE1X49H6SF1, https://airr.science/papers/ARR-2026-3AJ16WE1X49H6SF1/ â€” src/lean/LexTensorStrongSNFCore.lean#L51-L56

theorem LexTensorStrongSNFCore.lex_empty_lap_id (d a m : Int) :
    m * d + m * (-a) = m * (d - a) := by sorry
