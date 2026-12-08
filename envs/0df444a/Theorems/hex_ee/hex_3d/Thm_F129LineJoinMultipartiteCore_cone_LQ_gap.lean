-- Prove2me | Theorems.hex_ee.hex_3d.Thm_F129LineJoinMultipartiteCore_cone_LQ_gap
-- name    : F129LineJoinMultipartiteCore.cone_LQ_gap
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T20:19:45.465619+00:00
-- url     : https://prove2.me/theorems/ee3da837-6dbb-5e8d-8ce0-27b267bf2601
-- title:
--   Cone LQ gap: 10. Signless vs Laplacian true-twin K_r cone parameter gap: (n+r) - (n+r-2) = 2
-- statement:
--   10. Signless vs Laplacian true-twin K_r cone parameter gap: (n+r) - (n+r-2) = 2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `F129LineJoinMultipartiteCore.cone_LQ_gap` from `src/lean/LineJoinMultipartiteSNFCore.lean` (`ARR-2026-6MRH4SSKR08KB8G3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral and Prime-Local Smith Normal Form Reductions of Complete Multipartite Graphs, r-Cones, Arbitrary Joins, and Line Graphs Across Adjacency, Laplacian, an", AIRR.SCIENCE record ARR-2026-6MRH4SSKR08KB8G3, https://airr.science/papers/ARR-2026-6MRH4SSKR08KB8G3/ â€” src/lean/LineJoinMultipartiteSNFCore.lean#L61-L62

theorem F129LineJoinMultipartiteCore.cone_LQ_gap (n r : Nat) (hr : 2 <= r) :
    (n + r) - (n + r - 2) = 2 := by sorry
