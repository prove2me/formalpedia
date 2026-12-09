-- Prove2me | Theorems.hex_de.hex_4c.Thm_GromovDistanceSNFCore_weighted_tree_mult_sum
-- name    : GromovDistanceSNFCore.weighted_tree_mult_sum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T02:03:48.369786+00:00
-- url     : https://prove2.me/theorems/de4c3634-475f-5065-9fb7-9e8bb074b83b
-- title:
--   Weighted tree mult sum: 8. Weighted tree uniform multiplicity sum (n >= 3): 2 + (n - 3) + 1 = n
-- statement:
--   8. Weighted tree uniform multiplicity sum (n >= 3): 2 + (n - 3) + 1 = n.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `GromovDistanceSNFCore.weighted_tree_mult_sum` from `src/lean/GromovDistanceSNFCore.lean` (`ARR-2026-5YV4MYKDFN89BT4P`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Gromov-Product Congruence for Graph Distance Matrices: Topology Invariance of Weighted Block-Cut Graphs, Pairwise-Coprime Weighted Trees, Mix", AIRR.SCIENCE record ARR-2026-5YV4MYKDFN89BT4P, https://airr.science/papers/ARR-2026-5YV4MYKDFN89BT4P/ â€” src/lean/GromovDistanceSNFCore.lean#L60-L63

theorem GromovDistanceSNFCore.weighted_tree_mult_sum (n : Nat) (hn : 3 <= n) :
    2 + (n - 3) + 1 = n := by sorry
