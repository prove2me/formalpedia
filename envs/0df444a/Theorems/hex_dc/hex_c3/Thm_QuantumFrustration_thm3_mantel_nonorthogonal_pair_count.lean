-- Prove2me | Theorems.hex_dc.hex_c3.Thm_QuantumFrustration_thm3_mantel_nonorthogonal_pair_count
-- name    : QuantumFrustration.thm3_mantel_nonorthogonal_pair_count
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T14:34:40.152306+00:00
-- url     : https://prove2.me/theorems/dcc366a1-a581-5e73-8d06-b2a8dd58075f
-- title:
--   Thm3 mantel nonorthogonal pair count
-- statement:
--   Theorem 3: Exact Mantel non-orthogonal squared-weight identity for even `r = 2*m`: `8 * (m*(2*m - 1) - m*m) = 2*r*(r - 2)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumFrustration.thm3_mantel_nonorthogonal_pair_count` from `src/lean/QuantumFrustrationCore.lean` (`ARR-2026-4MMA6CJ0ZY9S9R8C`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Quantum Frustration Capacity of Connection Laplacians: The Hadamard-Fourier Dichotomy on K_{r,r}, Mantel's Theorem for r == 2 (mod 4), and Exact Real-vs-Complex", AIRR.SCIENCE record ARR-2026-4MMA6CJ0ZY9S9R8C, https://airr.science/papers/ARR-2026-4MMA6CJ0ZY9S9R8C/ â€” src/lean/QuantumFrustrationCore.lean#L59-L70

import Definitions.hex_4a.hex_fc.Def_QuantumFrustrationCore_9S9R8C

open QuantumFrustration QuantumFrustration.ZEis QuantumFrustration.ZCyc8

theorem QuantumFrustration.thm3_mantel_nonorthogonal_pair_count (m : Int) :
    let r := 2 * m
    8 * (m * (2 * m - 1) - m * m) = 2 * r * (r - 2) := by sorry
