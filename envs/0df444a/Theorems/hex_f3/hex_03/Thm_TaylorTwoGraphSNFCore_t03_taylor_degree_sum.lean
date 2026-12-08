-- Prove2me | Theorems.hex_f3.hex_03.Thm_TaylorTwoGraphSNFCore_t03_taylor_degree_sum
-- name    : TaylorTwoGraphSNFCore.t03_taylor_degree_sum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T10:04:15.384958+00:00
-- url     : https://prove2.me/theorems/f303d98f-e417-5208-8778-b4d38005e4f7
-- title:
--   T03 taylor degree sum (ARR-2026-5SHVQ7F8K3876RQE)
-- statement:
--   Formalized theorem `TaylorTwoGraphSNFCore.t03_taylor_degree_sum` from **Integral Smith Normal Forms of Taylor Graphs and Antipodal Two-Graph Covers: Half-Rank Collapse, Conference Laws, and Order-52 Cospectral Splitting** (`ARR-2026-5SHVQ7F8K3876RQE`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/TaylorTwoGraphSNFCore.lean` (`ARR-2026-5SHVQ7F8K3876RQE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Taylor Graphs and Antipodal Two-Graph Covers: Half-Rank Collapse, Conference Laws, and Order-52 Cospectral Splitting", AIRR.SCIENCE record ARR-2026-5SHVQ7F8K3876RQE, https://airr.science/papers/ARR-2026-5SHVQ7F8K3876RQE/ â€” src/lean/TaylorTwoGraphSNFCore.lean#L10-L11

theorem TaylorTwoGraphSNFCore.t03_taylor_degree_sum (v k c1 : Nat) (hk : k = v - 1) (hv : v >= 1) (hc1 : c1 <= k) :
    1 + (k - c1) + c1 = v := by sorry
