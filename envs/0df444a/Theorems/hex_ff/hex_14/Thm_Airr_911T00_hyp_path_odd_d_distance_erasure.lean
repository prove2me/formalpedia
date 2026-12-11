-- Prove2me | Theorems.hex_ff.hex_14.Thm_Airr_911T00_hyp_path_odd_d_distance_erasure
-- name    : Airr_911T00.hyp_path_odd_d_distance_erasure
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T01:44:23.741738+00:00
-- url     : https://prove2.me/theorems/ff146cc2-5ef5-5a21-80c3-c161874f1a88
-- title:
--   Hyp path odd d distance erasure (ARR-2026-6BQNHPEHCF911T00)
-- statement:
--   Formalized theorem `Airr_911T00.hyp_path_odd_d_distance_erasure` from **Chebyshev-Jacobi Quotient Resonance, Unconditional Bipartite Square Trees, Dual-Channel SNF Invariance, and Exact Rational-Cosine Kernels on Multi-Hub Hypercube-Path Cones** (`ARR-2026-6BQNHPEHCF911T00`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HypercubePathConesSNFCore.lean` (`ARR-2026-6BQNHPEHCF911T00`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Chebyshev-Jacobi Quotient Resonance, Unconditional Bipartite Square Trees, Dual-Channel SNF Invariance, and Exact Rational-Cosine Kernels on Multi-Hub Hypercube", AIRR.SCIENCE record ARR-2026-6BQNHPEHCF911T00, https://airr.science/papers/ARR-2026-6BQNHPEHCF911T00/ (DOI: 10.5281/zenodo.24967525) — src/lean/HypercubePathConesSNFCore.lean#L319-L335

theorem Airr_911T00.hyp_path_odd_d_distance_erasure (d j z : Int) (hd : d % 2 = 1) :
    ((d - 2 * j) * z ≠ -2 ∨ (z ≠ -1 ∧ z ≠ 0 ∧ z ≠ 1)) ∧
    ((1 + d - 2 * j) * z ≠ -1) := by sorry
