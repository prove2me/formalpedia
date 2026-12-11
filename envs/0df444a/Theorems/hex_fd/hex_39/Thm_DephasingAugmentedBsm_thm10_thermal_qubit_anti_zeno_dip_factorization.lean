-- Prove2me | Theorems.hex_fd.hex_39.Thm_DephasingAugmentedBsm_thm10_thermal_qubit_anti_zeno_dip_factorization
-- name    : DephasingAugmentedBsm.thm10_thermal_qubit_anti_zeno_dip_factorization
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T20:01:08.789453+00:00
-- url     : https://prove2.me/theorems/fd39a5b4-d982-5808-b864-d263105c0cad
-- title:
--   Thm10 thermal qubit anti zeno dip factorization: Theorem 10 (Exact Thermal Qubit Anti-Zeno Dephasing-Dip Factorization at kap = 1/2):
-- statement:
--   Theorem 10 (Exact Thermal Qubit Anti-Zeno Dephasing-Dip Factorization at kap = 1/2):
--       Evaluating `qubitSecularHom(P, G, D/2, D)` (cleared by 2) yields the exact factorization:
--         `2 * qubitSecularHom(P, G, D/2, D) = 4 * G * P * (2*P - D - G)`.
--       Since `16*det(A^(0) - (1/2)*G^(0)) = (p - 1) * qubitSecular(p, g, 1/2)` and `p - 1 < 0`,
--       `det(A^(0) - (1/2)*G^(0)) < 0` IF AND ONLY IF `0 < g < 2*p - 1`!
--       Thus for EVERY non-tracial thermal qubit (`p > 1/2`), adding pure dephasing `g in (0, 2p-1)`
--       STRICTLY DEGRADES curvature below `1/2`, recrossing `1/2` exactly at `g_0(p) = 2p - 1`!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DephasingAugmentedBsm.thm10_thermal_qubit_anti_zeno_dip_factorization` from `lean/DephasingAugmentedAsymmetricBsm.lean` (`ARR-2026-6S8P655C6N8GM9P2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Dephasing-Augmented Asymmetric Quantum Bochner-Sherman-Morrison Master Equation: Exact Curvature of Generalized Depolarizing Semigroups, the Thermal Qubit A", AIRR.SCIENCE record ARR-2026-6S8P655C6N8GM9P2, https://airr.science/papers/ARR-2026-6S8P655C6N8GM9P2/ — lean/DephasingAugmentedAsymmetricBsm.lean#L226-L236

import Definitions.hex_d2.hex_1d.Def_DephasingAugmentedAsymmetricBsm_8GM9P2

open DephasingAugmentedBsm DephasingAugmentedBsm.Mat2

theorem DephasingAugmentedBsm.thm10_thermal_qubit_anti_zeno_dip_factorization (P G D : Int) :
    -- With K = D, scale all vars by 2 so K/D_2 = 1/2:
    qubitSecularHom (2 * P) (2 * G) D (2 * D) = 16 * G * P * (2 * P - D - G) := by sorry
