-- Prove2me | Theorems.hex_df.hex_ed.Thm_Airr_911T00_hyp_path_deg_sum_total
-- name    : Airr_911T00.hyp_path_deg_sum_total
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T01:43:59.854112+00:00
-- url     : https://prove2.me/theorems/dfed430c-4eca-5806-92cc-6e0f7cc1871a
-- title:
--   Hyp path deg sum total (ARR-2026-6BQNHPEHCF911T00)
-- statement:
--   Formalized theorem `Airr_911T00.hyp_path_deg_sum_total` from **Chebyshev-Jacobi Quotient Resonance, Unconditional Bipartite Square Trees, Dual-Channel SNF Invariance, and Exact Rational-Cosine Kernels on Multi-Hub Hypercube-Path Cones** (`ARR-2026-6BQNHPEHCF911T00`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HypercubePathConesSNFCore.lean` (`ARR-2026-6BQNHPEHCF911T00`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Chebyshev-Jacobi Quotient Resonance, Unconditional Bipartite Square Trees, Dual-Channel SNF Invariance, and Exact Rational-Cosine Kernels on Multi-Hub Hypercube", AIRR.SCIENCE record ARR-2026-6BQNHPEHCF911T00, https://airr.science/papers/ARR-2026-6BQNHPEHCF911T00/ (DOI: 10.5281/zenodo.24967525) — src/lean/HypercubePathConesSNFCore.lean#L63-L79

theorem Airr_911T00.hyp_path_deg_sum_total (d n : Nat) (hn : 2 ≤ n) :
    (2 * (d + 1) + (n - 2) * (d + 2) = n * d + 2 * n - 2) ∧
    (2 * d + (n - 2) * (2 * d) = 2 * n * d - 2 * d) ∧
    (2 * (2 * d + 1) + (n - 2) * (3 * d + 2) = 3 * n * d + 2 * n - 2 * d - 2) := by sorry
