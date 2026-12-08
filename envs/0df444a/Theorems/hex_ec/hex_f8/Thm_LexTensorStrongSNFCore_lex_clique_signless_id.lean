-- Prove2me | Theorems.hex_ec.hex_f8.Thm_LexTensorStrongSNFCore_lex_clique_signless_id
-- name    : LexTensorStrongSNFCore.lex_clique_signless_id
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T21:58:18.607006+00:00
-- url     : https://prove2.me/theorems/ecf88fe6-f2a1-5670-8e20-ecab860f2601
-- title:
--   Lex clique signless id: Signless-Laplacian clique-composition specialization (X = m*d + (m - 2), Y = a + 1):
-- statement:
--   Signless-Laplacian clique-composition specialization (X = m*d + (m - 2), Y = a + 1):
--       (m * d + (m - 2)) + m * (a + 1) = m * (d + a) + 2 * (m - 1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LexTensorStrongSNFCore.lex_clique_signless_id` from `src/lean/LexTensorStrongSNFCore.lean` (`ARR-2026-3AJ16WE1X49H6SF1`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Block-Unimodular Reductions of Lexicographic, Tensor, and Strong Graph Products: Non-Commuting Kronecker Rank-1 Collapse, Bipartite Double Co", AIRR.SCIENCE record ARR-2026-3AJ16WE1X49H6SF1, https://airr.science/papers/ARR-2026-3AJ16WE1X49H6SF1/ â€” src/lean/LexTensorStrongSNFCore.lean#L65-L70

theorem LexTensorStrongSNFCore.lex_clique_signless_id (d a m : Int) :
    (m * d + (m - 2)) + m * (a + 1) = m * (d + a) + 2 * (m - 1) := by sorry
