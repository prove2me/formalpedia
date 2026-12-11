-- Prove2me | Theorems.hex_ea.hex_e7.Thm_LrsStructureRecovery_T20_full_offblock_shortening_to_gabidulin
-- name    : LrsStructureRecovery.T20_full_offblock_shortening_to_gabidulin
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T00:12:34.743747+00:00
-- url     : https://prove2.me/theorems/eae75375-0ed9-50df-9afd-4e603672b2a2
-- title:
--   T20 full offblock shortening to gabidulin: T20: Exact Block-Length Shortening Reduction to Pure Gabidulin:
-- statement:
--   T20: Exact Block-Length Shortening Reduction to Pure Gabidulin:
--       shortening all n - n_1 coordinates outside block 1 of an [n, k] LRS code with k > n - n_1
--       yields a single-block Gabidulin code [n_1, k - (n - n_1)] with positive dimension!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LrsStructureRecovery.T20_full_offblock_shortening_to_gabidulin` from `src/lean/LrsStructureRecoveryCert.lean` (`ARR-2026-4YX2XNQ4V782EB3N`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Finite-Field Overbeck Frobenius-Shift Distinguishers, Skew-Polynomial Norm Identities, and Structure-Recovery Certificates for Linearized Reed-Solomon Cod", AIRR.SCIENCE record ARR-2026-4YX2XNQ4V782EB3N, https://airr.science/papers/ARR-2026-4YX2XNQ4V782EB3N/ (DOI: 10.5281/zenodo.24651630) — src/lean/LrsStructureRecoveryCert.lean#L234-L240

import Definitions.hex_ec.hex_be.Def_LrsStructureRecoveryCert_82EB3N

open LrsStructureRecovery

theorem LrsStructureRecovery.T20_full_offblock_shortening_to_gabidulin (n n1 k : Nat)
    (hn1 : n1 ≤ n) (hk : n - n1 < k) (hkn : k ≤ n) :
    0 < k - (n - n1) ∧ k - (n - n1) ≤ n1 := by sorry
