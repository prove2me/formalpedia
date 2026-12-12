-- Prove2me | Theorems.hex_f0.hex_94.Thm_CoolingCodesOptimalBounds_T08_family_B_unconditional_z_exact
-- name    : CoolingCodesOptimalBounds.T08_family_B_unconditional_z_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T23:42:11.121509+00:00
-- url     : https://prove2.me/theorems/f094cbba-78a7-5017-baaa-e6efc6cdfcab
-- title:
--   T08 family B unconditional z exact: T08: BRAND-NEW DUAL FAMILY B Exact z-Evaluation z_{w-1}(ell * w) = ell (Theorem 2 Part 2!):
-- statement:
--   T08: BRAND-NEW DUAL FAMILY B Exact z-Evaluation z_{w-1}(ell * w) = ell (Theorem 2 Part 2!):
--       For EVERY w >= 5 and EVERY ell >= 1 with 3 * ell <= w - 2, zClosedForm w (ell * w) = ell!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CoolingCodesOptimalBounds.T08_family_B_unconditional_z_exact` from `src/lean/CoolingCodesCert.lean` (`ARR-2026-3Z52WEEHN48QF96M`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal O(1) Closed-Form Hypergraph Bounds, Dual Gap-Closing BIBD/RBIBD Families, and Even-t Residual-Degree Refinement for (n, t, w, w-2)-Cooling Codes", AIRR.SCIENCE record ARR-2026-3Z52WEEHN48QF96M, https://airr.science/papers/ARR-2026-3Z52WEEHN48QF96M/ (DOI: 10.5281/zenodo.24641982) — src/lean/CoolingCodesCert.lean#L201-L227

import Definitions.hex_fe.hex_ce.Def_CoolingCodesCert_8QF96M

open CoolingCodesOptimalBounds

theorem CoolingCodesOptimalBounds.T08_family_B_unconditional_z_exact (w ell : Nat) (hw : 5 ≤ w) (hl1 : 1 ≤ ell) (hl3 : 3 * ell ≤ w - 2) :
    zClosedForm w (ell * w) = ell := by sorry
