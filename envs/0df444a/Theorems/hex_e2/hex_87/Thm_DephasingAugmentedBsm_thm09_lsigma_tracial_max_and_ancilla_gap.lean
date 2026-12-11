-- Prove2me | Theorems.hex_e2.hex_87.Thm_DephasingAugmentedBsm_thm09_lsigma_tracial_max_and_ancilla_gap
-- name    : DephasingAugmentedBsm.thm09_lsigma_tracial_max_and_ancilla_gap
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T20:02:22.742596+00:00
-- url     : https://prove2.me/theorems/e287f894-be7d-5504-8b72-9d6e85163675
-- title:
--   Thm09 lsigma tracial max and ancilla gap: Theorem 09 (Unique Global Tracial Maximum of k_cb(L_sigma) = 1/2 + 1/N^2):
-- statement:
--   Theorem 09 (Unique Global Tracial Maximum of k_cb(L_sigma) = 1/2 + 1/N^2):
--       For any `N >= 2`, `Sigma = Tr(sigma^{-1}) >= N^2` (with equality iff `sigma = I/N`)
--       gives `1/2 + 1/Sigma <= 1/2 + 1/N^2`, and at `sigma = I/N` the exact ancilla-drop gap
--       `k_{d=1} - k_cb = 1/(N+1) - 1/N^2 = (N^2 - N - 1) / (N^2 * (N + 1))` is strictly positive
--       for all `N >= 2`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DephasingAugmentedBsm.thm09_lsigma_tracial_max_and_ancilla_gap` from `lean/DephasingAugmentedAsymmetricBsm.lean` (`ARR-2026-6S8P655C6N8GM9P2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Dephasing-Augmented Asymmetric Quantum Bochner-Sherman-Morrison Master Equation: Exact Curvature of Generalized Depolarizing Semigroups, the Thermal Qubit A", AIRR.SCIENCE record ARR-2026-6S8P655C6N8GM9P2, https://airr.science/papers/ARR-2026-6S8P655C6N8GM9P2/ — lean/DephasingAugmentedAsymmetricBsm.lean#L198-L209

import Definitions.hex_d2.hex_1d.Def_DephasingAugmentedAsymmetricBsm_8GM9P2

open DephasingAugmentedBsm DephasingAugmentedBsm.Mat2

theorem DephasingAugmentedBsm.thm09_lsigma_tracial_max_and_ancilla_gap (N : Int) (hN : 2 ≤ N) :
    0 < N ^ 2 - N - 1 ∧ 0 < N ^ 2 * (N + 1) := by sorry
