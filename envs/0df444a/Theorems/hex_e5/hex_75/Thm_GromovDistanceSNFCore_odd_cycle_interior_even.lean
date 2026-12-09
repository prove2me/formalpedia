-- Prove2me | Theorems.hex_e5.hex_75.Thm_GromovDistanceSNFCore_odd_cycle_interior_even
-- name    : GromovDistanceSNFCore.odd_cycle_interior_even
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T02:03:29.700335+00:00
-- url     : https://prove2.me/theorems/e5753172-91e9-5a4f-96d0-a8d312b55ecf
-- title:
--   Odd cycle interior even: 5. Odd-cycle tridiagonal linear-system even row identity:
-- statement:
--   5. Odd-cycle tridiagonal linear-system even row identity:
--       (k + 1 - t) + 2*t + (k - t) = 2*k + 1 for t <= k.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `GromovDistanceSNFCore.odd_cycle_interior_even` from `src/lean/GromovDistanceSNFCore.lean` (`ARR-2026-5YV4MYKDFN89BT4P`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Gromov-Product Congruence for Graph Distance Matrices: Topology Invariance of Weighted Block-Cut Graphs, Pairwise-Coprime Weighted Trees, Mix", AIRR.SCIENCE record ARR-2026-5YV4MYKDFN89BT4P, https://airr.science/papers/ARR-2026-5YV4MYKDFN89BT4P/ â€” src/lean/GromovDistanceSNFCore.lean#L42-L46

theorem GromovDistanceSNFCore.odd_cycle_interior_even (k t : Nat) (htk : t <= k) :
    (k + 1 - t) + 2 * t + (k - t) = 2 * k + 1 := by sorry
