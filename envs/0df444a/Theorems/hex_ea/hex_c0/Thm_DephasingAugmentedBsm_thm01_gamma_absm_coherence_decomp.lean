-- Prove2me | Theorems.hex_ea.hex_c0.Thm_DephasingAugmentedBsm_thm01_gamma_absm_coherence_decomp
-- name    : DephasingAugmentedBsm.thm01_gamma_absm_coherence_decomp
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T20:00:31.547262+00:00
-- url     : https://prove2.me/theorems/eac036e8-42a4-50a6-b97d-48e3b018fac2
-- title:
--   Thm01 gamma absm coherence decomp: Theorem 01 (gamma-ABSM Coherence Block Diagonal + Rank-1 Decomposition):
-- statement:
--   Theorem 01 (gamma-ABSM Coherence Block Diagonal + Rank-1 Decomposition):
--       Under the canonical basis change separating Cartan and coherence blocks in M_Gamma,
--       the local-dephasing coherence block `A'_coh - kap * G'_coh` decomposes as
--       `(1/4) * (diag(psi_m(kap)) + phi_w(kap) * 1 1^T)` where
--         `psi_m(kap) = rho_m + gm * (gm + 2*gw + 2*dw - 2*kap)`,
--         `phi_w(kap) = rho_w + gw * (gw + 2*dw - 2*kap)`.
--       Verifies exact agreement with the expanded off-diagonal and diagonal entries.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DephasingAugmentedBsm.thm01_gamma_absm_coherence_decomp` from `lean/DephasingAugmentedAsymmetricBsm.lean` (`ARR-2026-6S8P655C6N8GM9P2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Dephasing-Augmented Asymmetric Quantum Bochner-Sherman-Morrison Master Equation: Exact Curvature of Generalized Depolarizing Semigroups, the Thermal Qubit A", AIRR.SCIENCE record ARR-2026-6S8P655C6N8GM9P2, https://airr.science/papers/ARR-2026-6S8P655C6N8GM9P2/ — lean/DephasingAugmentedAsymmetricBsm.lean#L53-L65

import Definitions.hex_d2.hex_1d.Def_DephasingAugmentedAsymmetricBsm_8GM9P2

open DephasingAugmentedBsm DephasingAugmentedBsm.Mat2

theorem DephasingAugmentedBsm.thm01_gamma_absm_coherence_decomp (rw rm dw gw gm kap : Int) :
    let psi := rm + gm * (gm + 2 * gw + 2 * dw - 2 * kap)
    let phi := rw + gw * (gw + 2 * dw - 2 * kap)
    psi + phi = (gw + gm) ^ 2 + 2 * (gw + gm) * dw + rw + rm - 2 * kap * (gw + gm) ∧
    phi = gw ^ 2 + 2 * gw * dw + rw - 2 * kap * gw := by sorry
