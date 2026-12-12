-- Prove2me | Theorems.hex_ff.hex_95.Thm_CoolingCodesOptimalBounds_T19_concrete_open_gap_family_B
-- name    : CoolingCodesOptimalBounds.T19_concrete_open_gap_family_B
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T23:43:23.19617+00:00
-- url     : https://prove2.me/theorems/ff9538e7-bc80-547b-9fe6-9cc151f47157
-- title:
--   T19 concrete open gap family B: T19: Concrete Open-Gap Verification of Brand-New Dual Family B (2w - 1 RBIBD) at w in {8, 9, 10, 11, 12}!
-- statement:
--   T19: Concrete Open-Gap Verification of Brand-New Dual Family B (2w - 1 RBIBD) at w in {8, 9, 10, 11, 12}!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CoolingCodesOptimalBounds.T19_concrete_open_gap_family_B` from `src/lean/CoolingCodesCert.lean` (`ARR-2026-3Z52WEEHN48QF96M`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal O(1) Closed-Form Hypergraph Bounds, Dual Gap-Closing BIBD/RBIBD Families, and Even-t Residual-Degree Refinement for (n, t, w, w-2)-Cooling Codes", AIRR.SCIENCE record ARR-2026-3Z52WEEHN48QF96M, https://airr.science/papers/ARR-2026-3Z52WEEHN48QF96M/ (DOI: 10.5281/zenodo.24641982) — src/lean/CoolingCodesCert.lean#L376-L383

import Definitions.hex_fe.hex_ce.Def_CoolingCodesCert_8QF96M

open CoolingCodesOptimalBounds

theorem CoolingCodesOptimalBounds.T19_concrete_open_gap_family_B :
    zClosedForm 8 8 = 1 ∧ 8 - 3 ≤ 7 ∧ 7 < (8 - 3) * ((8 - 2) / 3) - 1 ∧
    zClosedForm 9 9 = 1 ∧ 9 - 3 ≤ 8 ∧ 8 < (9 - 3) * ((9 - 2) / 3) - 1 ∧
    zClosedForm 10 10 = 1 ∧ 10 - 3 ≤ 9 ∧ 9 < (10 - 3) * ((10 - 2) / 3) - 1 ∧
    zClosedForm 11 11 = 1 ∧ 11 - 3 ≤ 10 ∧ 10 < (11 - 3) * ((11 - 2) / 3) - 1 ∧
    zClosedForm 11 22 = 2 ∧ 11 - 3 ≤ 21 ∧ 21 < (11 - 3) * ((11 - 2) / 3) - 1 := by sorry
