-- Prove2me | Theorems.hex_de.hex_0b.Thm_F129LineJoinMultipartiteCore_kirchhoff_exponent_balance
-- name    : F129LineJoinMultipartiteCore.kirchhoff_exponent_balance
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T20:21:10.040484+00:00
-- url     : https://prove2.me/theorems/de0b659e-949f-5410-b869-25c12bbf0f84
-- title:
--   Kirchhoff exponent balance: 15. Kirchhoff spanning-tree degree balance: (a - 2) + (n - a) = n - 2 for a >= 2 and a <= n
-- statement:
--   15. Kirchhoff spanning-tree degree balance: (a - 2) + (n - a) = n - 2 for a >= 2 and a <= n.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `F129LineJoinMultipartiteCore.kirchhoff_exponent_balance` from `src/lean/LineJoinMultipartiteSNFCore.lean` (`ARR-2026-6MRH4SSKR08KB8G3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral and Prime-Local Smith Normal Form Reductions of Complete Multipartite Graphs, r-Cones, Arbitrary Joins, and Line Graphs Across Adjacency, Laplacian, an", AIRR.SCIENCE record ARR-2026-6MRH4SSKR08KB8G3, https://airr.science/papers/ARR-2026-6MRH4SSKR08KB8G3/ â€” src/lean/LineJoinMultipartiteSNFCore.lean#L100-L101

theorem F129LineJoinMultipartiteCore.kirchhoff_exponent_balance (n a : Nat) (ha : 2 <= a) (han : a <= n) :
    (a - 2) + (n - a) = n - 2 := by sorry
