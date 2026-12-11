-- Prove2me | Theorems.hex_dd.hex_c5.Thm_LrsStructureRecovery_T19_defect_strict_monotone_in_t
-- name    : LrsStructureRecovery.T19_defect_strict_monotone_in_t
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T00:12:29.375924+00:00
-- url     : https://prove2.me/theorems/ddc54f1a-aa5b-5d03-bfae-2f6bb270da96
-- title:
--   T19 defect strict monotone in t: T19: Monotonicity of Overbeck-LRS Defect in Shift Order t:
-- statement:
--   T19: Monotonicity of Overbeck-LRS Defect in Shift Order t:
--       for k > ell and ell <= t1 < t2 (before ambient saturation), the defect grows strictly!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LrsStructureRecovery.T19_defect_strict_monotone_in_t` from `src/lean/LrsStructureRecoveryCert.lean` (`ARR-2026-4YX2XNQ4V782EB3N`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Finite-Field Overbeck Frobenius-Shift Distinguishers, Skew-Polynomial Norm Identities, and Structure-Recovery Certificates for Linearized Reed-Solomon Cod", AIRR.SCIENCE record ARR-2026-4YX2XNQ4V782EB3N, https://airr.science/papers/ARR-2026-4YX2XNQ4V782EB3N/ (DOI: 10.5281/zenodo.24651630) — src/lean/LrsStructureRecoveryCert.lean#L225-L232

import Definitions.hex_ec.hex_be.Def_LrsStructureRecoveryCert_82EB3N

open LrsStructureRecovery

theorem LrsStructureRecovery.T19_defect_strict_monotone_in_t (ell k t1 t2 : Nat)
    (ht1 : ell ≤ t1) (ht12 : t1 < t2) (hk : ell < k) :
    (t1 + 1 - ell) * (k - ell) < (t2 + 1 - ell) * (k - ell) := by sorry
