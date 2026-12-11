-- Prove2me | Theorems.hex_fd.hex_10.Thm_Airr_911T00_hyp_path_dual_bipartite
-- name    : Airr_911T00.hyp_path_dual_bipartite
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T01:44:11.727792+00:00
-- url     : https://prove2.me/theorems/fd106a68-132d-50eb-a804-d8f9fbffbfb0
-- title:
--   Hyp path dual bipartite (ARR-2026-6BQNHPEHCF911T00)
-- statement:
--   Formalized theorem `Airr_911T00.hyp_path_dual_bipartite` from **Chebyshev-Jacobi Quotient Resonance, Unconditional Bipartite Square Trees, Dual-Channel SNF Invariance, and Exact Rational-Cosine Kernels on Multi-Hub Hypercube-Path Cones** (`ARR-2026-6BQNHPEHCF911T00`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HypercubePathConesSNFCore.lean` (`ARR-2026-6BQNHPEHCF911T00`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Chebyshev-Jacobi Quotient Resonance, Unconditional Bipartite Square Trees, Dual-Channel SNF Invariance, and Exact Rational-Cosine Kernels on Multi-Hub Hypercube", AIRR.SCIENCE record ARR-2026-6BQNHPEHCF911T00, https://airr.science/papers/ARR-2026-6BQNHPEHCF911T00/ (DOI: 10.5281/zenodo.24967525) — src/lean/HypercubePathConesSNFCore.lean#L305-L313

theorem Airr_911T00.hyp_path_dual_bipartite (w1 w2 i1 i2 : Nat)
    (hc : (w1 + w2) % 2 = 1 ∧ i1 = i2 ∨ w1 = w2 ∧ (i1 + i2) % 2 = 1)
    (ht : (w1 + w2) % 2 = 1 ∧ (i1 + i2) % 2 = 1) :
    ((w1 + i1) % 2 ≠ (w2 + i2) % 2) ∧ ((w1 + i1) % 2 = (w2 + i2) % 2) := by sorry
