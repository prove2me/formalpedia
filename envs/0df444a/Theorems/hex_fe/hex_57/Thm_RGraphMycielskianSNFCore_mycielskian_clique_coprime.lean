-- Prove2me | Theorems.hex_fe.hex_57.Thm_RGraphMycielskianSNFCore_mycielskian_clique_coprime
-- name    : RGraphMycielskianSNFCore.mycielskian_clique_coprime
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T14:45:01.146515+00:00
-- url     : https://prove2.me/theorems/fe575803-7337-5ee8-970c-e82ad58bdcbc
-- title:
--   Mycielskian clique coprime: 13. Consecutive coprimality for M_r(K_n): gcd(n - 1, n) = 1
-- statement:
--   13. Consecutive coprimality for M_r(K_n): gcd(n - 1, n) = 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `RGraphMycielskianSNFCore.mycielskian_clique_coprime` from `src/lean/RGraphMycielskianSNFCore.lean` (`ARR-2026-0B7KM8V45E8Y3SHC`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Cvetkovic's R-Graphs, Generalized (a,k)-Parallel-Subdivision Operators, and Generalized Mycielskians: Local-Global Cut/", AIRR.SCIENCE record ARR-2026-0B7KM8V45E8Y3SHC, https://airr.science/papers/ARR-2026-0B7KM8V45E8Y3SHC/ â€” src/lean/RGraphMycielskianSNFCore.lean#L110-L117

theorem RGraphMycielskianSNFCore.mycielskian_clique_coprime (n : Nat) (hn : 1 <= n) :
    Nat.gcd (n - 1) n = 1 := by sorry
