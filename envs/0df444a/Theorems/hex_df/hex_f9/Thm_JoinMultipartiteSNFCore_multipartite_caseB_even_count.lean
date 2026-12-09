-- Prove2me | Theorems.hex_df.hex_f9.Thm_JoinMultipartiteSNFCore_multipartite_caseB_even_count
-- name    : JoinMultipartiteSNFCore.multipartite_caseB_even_count
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T03:13:00.582873+00:00
-- url     : https://prove2.me/theorems/dff941e4-07b8-5378-bc1b-4b62c7e2e3f1
-- title:
--   Multipartite case B even count: 6. Theorem 3.1(ii), Case B (r2 = 0, even kappa, s >= 2): factor count equals N
-- statement:
--   6. Theorem 3.1(ii), Case B (r2 = 0, even kappa, s >= 2): factor count equals N.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `JoinMultipartiteSNFCore.multipartite_caseB_even_count` from `src/lean/JoinMultipartiteSNFCore.lean` (`ARR-2026-60WA7KG71N8B98FE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Graph Joins, Complete Multipartite Graphs, Generalized Wheels, and Lexicographic Products via Augmented Unimodular Cong", AIRR.SCIENCE record ARR-2026-60WA7KG71N8B98FE, https://airr.science/papers/ARR-2026-60WA7KG71N8B98FE/ â€” src/lean/JoinMultipartiteSNFCore.lean#L44-L48

theorem JoinMultipartiteSNFCore.multipartite_caseB_even_count (N k r1 s : Nat)
    (hk : k = r1 + s) (hs : s ≥ 2) (hN : N ≥ r1 + 2 * s) :
    (k - 1) + (N - 2 * s - r1 + 2) + (s - 2) + 1 = N := by sorry
