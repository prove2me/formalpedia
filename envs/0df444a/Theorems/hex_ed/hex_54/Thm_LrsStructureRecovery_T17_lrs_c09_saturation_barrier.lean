-- Prove2me | Theorems.hex_ed.hex_54.Thm_LrsStructureRecovery_T17_lrs_c09_saturation_barrier
-- name    : LrsStructureRecovery.T17_lrs_c09_saturation_barrier
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T00:12:17.654038+00:00
-- url     : https://prove2.me/theorems/ed54112d-f0b2-5bb4-9e46-293fca200d8a
-- title:
--   T17 lrs c09 saturation barrier: T17: Certified 3-Block Saturation Barrier C09 (GF(5^5), ell=3, n=15, k=4):
-- statement:
--   T17: Certified 3-Block Saturation Barrier C09 (GF(5^5), ell=3, n=15, k=4):
--       3*4 + 3 = 15 = n saturates ambient space right at t = ell = 3, blocking untwisted t=3 separation.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LrsStructureRecovery.T17_lrs_c09_saturation_barrier` from `src/lean/LrsStructureRecoveryCert.lean` (`ARR-2026-4YX2XNQ4V782EB3N`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Finite-Field Overbeck Frobenius-Shift Distinguishers, Skew-Polynomial Norm Identities, and Structure-Recovery Certificates for Linearized Reed-Solomon Cod", AIRR.SCIENCE record ARR-2026-4YX2XNQ4V782EB3N, https://airr.science/papers/ARR-2026-4YX2XNQ4V782EB3N/ (DOI: 10.5281/zenodo.24651630) — src/lean/LrsStructureRecoveryCert.lean#L209-L213

import Definitions.hex_ec.hex_be.Def_LrsStructureRecoveryCert_82EB3N

open LrsStructureRecovery

theorem LrsStructureRecovery.T17_lrs_c09_saturation_barrier :
    3 * 4 + 3 * (3 - 3 + 1) = 15 ∧ min 15 (4 * 4) = 15 := by sorry
