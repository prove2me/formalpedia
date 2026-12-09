-- Prove2me | Theorems.hex_f8.hex_fb.Thm_JoinMultipartiteSNFCore_lex_indep_dim
-- name    : JoinMultipartiteSNFCore.lex_indep_dim
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T03:14:05.672999+00:00
-- url     : https://prove2.me/theorems/f8fbb6dd-5837-5d4c-ae6c-9b440e38353c
-- title:
--   Lex indep dim: 17. Theorem 5.1(ii): Lexicographic independent blow-up G[bar{K_m}] dimension split
-- statement:
--   17. Theorem 5.1(ii): Lexicographic independent blow-up G[bar{K_m}] dimension split.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `JoinMultipartiteSNFCore.lex_indep_dim` from `src/lean/JoinMultipartiteSNFCore.lean` (`ARR-2026-60WA7KG71N8B98FE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Graph Joins, Complete Multipartite Graphs, Generalized Wheels, and Lexicographic Products via Augmented Unimodular Cong", AIRR.SCIENCE record ARR-2026-60WA7KG71N8B98FE, https://airr.science/papers/ARR-2026-60WA7KG71N8B98FE/ â€” src/lean/JoinMultipartiteSNFCore.lean#L165-L176

theorem JoinMultipartiteSNFCore.lex_indep_dim (n m : Nat) (hm : m ≥ 2) :
    n * (m - 2) + 2 * n = n * m := by sorry
