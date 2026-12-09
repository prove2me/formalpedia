-- Prove2me | Theorems.hex_dd.hex_0f.Thm_FrontierF131_hybrid_tree_hamming_exact_product
-- name    : FrontierF131.hybrid_tree_hamming_exact_product
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T22:45:25.624834+00:00
-- url     : https://prove2.me/theorems/dd0f756a-405b-5489-a3d4-354eb98c49b2
-- title:
--   Hybrid tree hamming exact product: 15. Hybrid tree-Hamming determinant product check for qs = (2^7, 4, 6):
-- statement:
--   15. Hybrid tree-Hamming determinant product check for qs = (2^7, 4, 6):
--       SNF core = [1^8, 2^7, 122], nonzero invariant product = 128 * 122 = 15616 = Delta.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FrontierF131.hybrid_tree_hamming_exact_product` from `src/lean/CartesianDistanceHammingSNFCore.lean` (`ARR-2026-6DW6TP5GA69CWAZZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Integral Smith Normal Forms of Distance Matrices on Cartesian Products, Mixed Hamming Graphs, and Arbitrary Tree-Hamming Hybrids", AIRR.SCIENCE record ARR-2026-6DW6TP5GA69CWAZZ, https://airr.science/papers/ARR-2026-6DW6TP5GA69CWAZZ/ â€” src/lean/CartesianDistanceHammingSNFCore.lean#L115-L121

theorem FrontierF131.hybrid_tree_hamming_exact_product :
    let prod_q : Nat := 128 * 4 * 6
    let delta : Nat := 7 * (1 * 64 * 4 * 6) + 3 * (128 * 6) + 5 * (128 * 4)
    delta = 15616 ∧ (128 * 122 : Nat) = 15616 ∧ prod_q = 3072 := by sorry
