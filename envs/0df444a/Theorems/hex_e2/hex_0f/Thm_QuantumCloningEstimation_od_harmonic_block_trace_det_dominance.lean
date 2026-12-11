-- Prove2me | Theorems.hex_e2.hex_0f.Thm_QuantumCloningEstimation_od_harmonic_block_trace_det_dominance
-- name    : QuantumCloningEstimation.od_harmonic_block_trace_det_dominance
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T01:10:47.308883+00:00
-- url     : https://prove2.me/theorems/e20f3925-6148-537b-9c20-3652d01aeaad
-- title:
--   Od harmonic block trace det dominance: Theorem 7 (Thm 3.1a): Exact O(d) harmonic 2x2 block matrix T(d, M, ell) has
-- statement:
--   Theorem 7 (Thm 3.1a): Exact O(d) harmonic 2x2 block matrix T(d, M, ell) has
--       trace independent of ell (2*M + d - 2) and determinant strictly exceeding -2*M
--       by (ell - 1)*(d + ell - 1) > 0 for every ell >= 2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumCloningEstimation.od_harmonic_block_trace_det_dominance` from `src/lean/QuantumCloningEstimation.lean` (`ARR-2026-0P333532DY9ZMAZT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Cloning and State-Estimation Geometry: Arbitrary-Weight Universal Secular Closure, Sharp Free Anti-Clone Thresholds, All-d/All-M O(d) Real-State P", AIRR.SCIENCE record ARR-2026-0P333532DY9ZMAZT, https://airr.science/papers/ARR-2026-0P333532DY9ZMAZT/ — src/lean/QuantumCloningEstimation.lean#L114-L128

theorem QuantumCloningEstimation.od_harmonic_block_trace_det_dominance (d M ell : Int)
    (hd : 2 ≤ d) (hell : 2 ≤ ell) :
    let tr := (ell - 1) + (2 * (M + 1 - ell) - 3 + d + ell)
    let det := (ell - 1) * (2 * (M + 1 - ell) - 3 + d + ell) - 2 * (M + 1 - ell) * ell
    tr = 2 * M + d - 2 ∧
    det + 2 * M = (ell - 1) * (d + ell - 1) ∧
    0 < det + 2 * M := by sorry
