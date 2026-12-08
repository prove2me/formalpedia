-- Prove2me | Theorems.hex_e6.hex_9d.Thm_RGraphMycielskianSNFCore_mycielskian_clique_mult
-- name    : RGraphMycielskianSNFCore.mycielskian_clique_mult
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T14:44:24.819223+00:00
-- url     : https://prove2.me/theorems/e69d1240-f9d8-53fc-91e3-9fc9275f5335
-- title:
--   Mycielskian clique mult: 12. Generalized Mycielskian M_r(K_n) invariant-factor multiplicity sum (n >= 2, r >= 2):
-- statement:
--   12. Generalized Mycielskian M_r(K_n) invariant-factor multiplicity sum (n >= 2, r >= 2):
--       (r * n - r + 2) + (r - 2) + 1 = r * n + 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `RGraphMycielskianSNFCore.mycielskian_clique_mult` from `src/lean/RGraphMycielskianSNFCore.lean` (`ARR-2026-0B7KM8V45E8Y3SHC`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Cvetkovic's R-Graphs, Generalized (a,k)-Parallel-Subdivision Operators, and Generalized Mycielskians: Local-Global Cut/", AIRR.SCIENCE record ARR-2026-0B7KM8V45E8Y3SHC, https://airr.science/papers/ARR-2026-0B7KM8V45E8Y3SHC/ â€” src/lean/RGraphMycielskianSNFCore.lean#L100-L108

theorem RGraphMycielskianSNFCore.mycielskian_clique_mult (n r : Nat) (hn : 2 <= n) (hr : 2 <= r) :
    (r * n - r + 2) + (r - 2) + 1 = r * n + 1 := by sorry
