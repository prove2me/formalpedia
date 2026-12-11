-- Prove2me | Theorems.hex_f5.hex_a8.Thm_DenseClusteringDyadicV3_similarity_sharp_equality_witness
-- name    : DenseClusteringDyadicV3.similarity_sharp_equality_witness
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T04:46:29.401348+00:00
-- url     : https://prove2.me/theorems/f5a80fe1-37bf-54cc-ac65-984d81f77816
-- title:
--   Similarity sharp equality witness: Theorem 4.3b: Exact sharp equality witness A = diag(s, 1) R_{pi/4}, D = diag(r, -r)
-- statement:
--   Theorem 4.3b: Exact sharp equality witness A = diag(s, 1) R_{pi/4}, D = diag(r, -r)
--       (cleared by 2*s over Int), proving S = (0, s*r; r/s, 0) satisfies S^2 = r^2 I and ‖S e₂‖ = s*r = κ(A)*r.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DenseClusteringDyadicV3.similarity_sharp_equality_witness` from `src/lean/DenseClusteringDyadicV3.lean` (`ARR-2026-31ED4MTKC18JPSDE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Elementary Dyadic Norm-Boost, Quantitative Finite-Time Spectral Gap Stability, and Sharp Counterexamples for the Dense-Family Transfer-Operator Clustering Crite", AIRR.SCIENCE record ARR-2026-31ED4MTKC18JPSDE, https://airr.science/papers/ARR-2026-31ED4MTKC18JPSDE/ (DOI: 10.5281/zenodo.24652408) — src/lean/DenseClusteringDyadicV3.lean#L390-L423

import Definitions.hex_b2.hex_f4.Def_DenseClusteringDyadicV3_8JPSDE

open DenseClusteringDyadicV3 DenseClusteringDyadicV3.Mat2

theorem DenseClusteringDyadicV3.similarity_sharp_equality_witness (r s : Int) :
    let R : Mat2 := ⟨1, -1, 1, 1⟩
    let Rinv : Mat2 := ⟨1, 1, -1, 1⟩
    let Asc : Mat2 := Mat2.mul ⟨s, 0, 0, 1⟩ R
    let Ainv_sc : Mat2 := Mat2.mul Rinv ⟨1, 0, 0, s⟩
    let D : Mat2 := ⟨r, 0, 0, -r⟩
    let S_full := Mat2.mul (Mat2.mul Asc D) Ainv_sc
    let S_cleared : Mat2 := ⟨0, s * s * r, r, 0⟩
    (Mat2.mul Asc Ainv_sc = Mat2.smul (2 * s) Mat2.id) ∧
    (S_full = Mat2.smul 2 S_cleared) ∧
    (Mat2.mul S_cleared S_cleared = Mat2.smul (s * s * r * r) Mat2.id) ∧
    (normSq2 (Mat2.apply S_cleared 0 1) = (s * s * r) * (s * s * r)) := by sorry
