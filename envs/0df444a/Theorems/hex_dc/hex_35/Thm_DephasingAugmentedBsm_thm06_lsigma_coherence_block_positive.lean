-- Prove2me | Theorems.hex_dc.hex_35.Thm_DephasingAugmentedBsm_thm06_lsigma_coherence_block_positive
-- name    : DephasingAugmentedBsm.thm06_lsigma_coherence_block_positive
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T20:02:10.935171+00:00
-- url     : https://prove2.me/theorems/dc357034-ad22-54ba-9f88-81cc9bfdd8bd
-- title:
--   Thm06 lsigma coherence block positive: Theorem 06 (Exact Positivity of Coherence Block & Denominator at kap = 1/2 + 1/Sigma):
-- statement:
--   Theorem 06 (Exact Positivity of Coherence Block & Denominator at kap = 1/2 + 1/Sigma):
--       For any `Sig > 2` (which holds for every N >= 2 since `Sigma >= N^2 >= 4`) and `0 < pw < 1`
--       (cleared with denominator `D > 0`: `0 < pw < D`, `SigN > 2*D`):
--       (1) `3 - 2*kap = 2*(SigN - D)/SigN > 0`, so `psi_m(kap) > 0` for all `m != w`;
--       (2) `3*Sig - 2*Sig*kap - 2*Sig*pw + 2 = 2*Sig*(1 - pw) > 0` at `2*Sig*kap = Sig + 2`,
--           so `1 + phi_w(kap)*sum_{m!=w} 1/psi_m(kap) > 0` unconditionally!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DephasingAugmentedBsm.thm06_lsigma_coherence_block_positive` from `lean/DephasingAugmentedAsymmetricBsm.lean` (`ARR-2026-6S8P655C6N8GM9P2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Dephasing-Augmented Asymmetric Quantum Bochner-Sherman-Morrison Master Equation: Exact Curvature of Generalized Depolarizing Semigroups, the Thermal Qubit A", AIRR.SCIENCE record ARR-2026-6S8P655C6N8GM9P2, https://airr.science/papers/ARR-2026-6S8P655C6N8GM9P2/ — lean/DephasingAugmentedAsymmetricBsm.lean#L151-L164

import Definitions.hex_d2.hex_1d.Def_DephasingAugmentedAsymmetricBsm_8GM9P2

open DephasingAugmentedBsm DephasingAugmentedBsm.Mat2

theorem DephasingAugmentedBsm.thm06_lsigma_coherence_block_positive (pw D SigN : Int)
    (hpw0 : 0 < pw) (hpw1 : pw < D) (hSig : 2 * D < SigN) :
    0 < 2 * (SigN - D) ∧
    -- Substitute 2*SigN*kap = SigN + 2*D into cleared `3*SigN*D - 2*SigN*kap*D - 2*SigN*pw + 2*D^2`:
    3 * SigN * D - (SigN + 2 * D) * D - 2 * SigN * pw + 2 * D ^ 2 = 2 * SigN * (D - pw) ∧
    0 < 2 * SigN * (D - pw) := by sorry
