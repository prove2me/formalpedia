-- Prove2me | Theorems.hex_e5.hex_b3.Thm_JoinMultipartiteSNFCore_multipartite_caseA_odd_count
-- name    : JoinMultipartiteSNFCore.multipartite_caseA_odd_count
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T03:12:43.694457+00:00
-- url     : https://prove2.me/theorems/e5b379d1-ee80-5654-ab8b-9a3c1e2610f5
-- title:
--   Multipartite case A odd count: 3. Theorem 3.1(ii), Case A (r2 >= 1, odd kappa): factor count equals N
-- statement:
--   3. Theorem 3.1(ii), Case A (r2 >= 1, odd kappa): factor count equals N.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `JoinMultipartiteSNFCore.multipartite_caseA_odd_count` from `src/lean/JoinMultipartiteSNFCore.lean` (`ARR-2026-60WA7KG71N8B98FE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Graph Joins, Complete Multipartite Graphs, Generalized Wheels, and Lexicographic Products via Augmented Unimodular Cong", AIRR.SCIENCE record ARR-2026-60WA7KG71N8B98FE, https://airr.science/papers/ARR-2026-60WA7KG71N8B98FE/ â€” src/lean/JoinMultipartiteSNFCore.lean#L26-L30

theorem JoinMultipartiteSNFCore.multipartite_caseA_odd_count (N k r1 r2 s : Nat)
    (hk : k = r1 + r2 + s) (hr2 : r2 ≥ 1) (hN : N ≥ r1 + 2 * (r2 + s)) :
    k + (N - 2 * (r2 + s) - r1) + (s + 1) + (r2 - 1) = N := by sorry
