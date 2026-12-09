-- Prove2me | Theorems.hex_e6.hex_13.Thm_ProperDelayMajorization_stability_psd_exact_identity
-- name    : ProperDelayMajorization.stability_psd_exact_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T15:13:22.355385+00:00
-- url     : https://prove2.me/theorems/e613112e-1bef-5e4f-93e9-0908962c2b90
-- title:
--   Stability psd exact identity: Exact algebraic identity powering Theorem 6.4:
-- statement:
--   Exact algebraic identity powering Theorem 6.4:
--       `(a + c)(a + c - 2s) - ((a - s)² + (c - s)²) = 2 (a c - s²)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ProperDelayMajorization.stability_psd_exact_identity` from `lean/ProperDelayMajorization.lean` (`ARR-2026-127X6SRKAV9ZSVFM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Proper-Delay Spectra Majorize Subspace Rotation: Exact Finsler Resource Laws for Passive Networks", AIRR.SCIENCE record ARR-2026-127X6SRKAV9ZSVFM, https://airr.science/papers/ARR-2026-127X6SRKAV9ZSVFM/ â€” lean/ProperDelayMajorization.lean#L369-L389

import Definitions.hex_4d.hex_2c.Def_ProperDelayMajorization_9ZSVFM

open ProperDelayMajorization ProperDelayMajorization.GInt ProperDelayMajorization.Herm2 GInt Herm2

theorem ProperDelayMajorization.stability_psd_exact_identity (a c s : Int) :
    (a + c) * (a + c - 2 * s) - ((a - s) * (a - s) + (c - s) * (c - s)) =
    2 * (a * c - s * s) := by sorry
