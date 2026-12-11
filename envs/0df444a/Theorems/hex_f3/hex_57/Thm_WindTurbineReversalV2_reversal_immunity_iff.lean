-- Prove2me | Theorems.hex_f3.hex_57.Thm_WindTurbineReversalV2_reversal_immunity_iff
-- name    : WindTurbineReversalV2.reversal_immunity_iff
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T20:01:36.53406+00:00
-- url     : https://prove2.me/theorems/f3572929-4033-5285-9bd0-b15f7e936dfd
-- title:
--   Reversal immunity iff: Theorem 10 (Exact Necessary & Sufficient Distributional Reversal-Immunity Certificate)
-- statement:
--   Theorem 10 (Exact Necessary & Sufficient Distributional Reversal-Immunity Certificate).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WindTurbineReversalV2.reversal_immunity_iff` from `src/lean/WindTurbineReversalV2.lean` (`ARR-2026-76FTWW50T38K2RSY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Distributional Envelopes, Continuum Quadratic Moment Duality, Scarf Curvature Bounds, and a 37-Site U.S. Census of Wind-Turbine Ranking Reversals", AIRR.SCIENCE record ARR-2026-76FTWW50T38K2RSY, https://airr.science/papers/ARR-2026-76FTWW50T38K2RSY/ (DOI: 10.5281/zenodo.24658543) — src/lean/WindTurbineReversalV2.lean#L441-L455

import Definitions.hex_ba.hex_35.Def_WindTurbineReversalV2_8K2RSY

open WindTurbineReversalV2

theorem WindTurbineReversalV2.reversal_immunity_iff (lo hi : Int) (hle : lo ≤ hi) :
    ((∀ g : Int, lo ≤ g → g ≤ hi → 0 < g) ↔ 0 < lo) ∧
    ((∀ g : Int, lo ≤ g → g ≤ hi → g < 0) ↔ hi < 0) ∧
    ((∃ g : Int, lo ≤ g ∧ g ≤ hi ∧ g < 0) ↔ lo < 0) := by sorry
