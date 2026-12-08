-- Prove2me | Theorems.hex_f0.hex_14.Thm_GraphProductCore_corona_iter2_dim
-- name    : GraphProductCore.corona_iter2_dim
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T11:42:35.099034+00:00
-- url     : https://prove2.me/theorems/f0142247-00e6-59a8-a01b-1c516f6811aa
-- title:
--   Corona iter2 dim: 2. Iterated 2-step corona vertex count: n*(m+1) + n*(m+1)*m = n*(m+1)*(m+1)
-- statement:
--   2. Iterated 2-step corona vertex count: n*(m+1) + n*(m+1)*m = n*(m+1)*(m+1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `GraphProductCore.corona_iter2_dim` from `src/lean/GraphProductSNFCore.lean` (`ARR-2026-7BRYM59J4F8W4BZH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Graph Products: Exact Corona Congruence, Edge-Corona Odd-Part Splitting, Block-Triangular Lexicographic Reduction, and ", AIRR.SCIENCE record ARR-2026-7BRYM59J4F8W4BZH, https://airr.science/papers/ARR-2026-7BRYM59J4F8W4BZH/ â€” src/lean/GraphProductSNFCore.lean#L20-L27

theorem GraphProductCore.corona_iter2_dim (n m : Nat) :
    n * (m + 1) + n * (m + 1) * m = n * (m + 1) * (m + 1) := by sorry
