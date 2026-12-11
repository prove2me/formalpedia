-- Prove2me | Theorems.hex_e8.hex_a4.Thm_WindTurbineReversalV2_sam_richter_rogosinski_hulls
-- name    : WindTurbineReversalV2.sam_richter_rogosinski_hulls
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T20:02:23.918143+00:00
-- url     : https://prove2.me/theorems/e8a4d707-21c7-565a-a4e2-13bfe0574209
-- title:
--   Sam richter rogosinski hulls: Theorem 16 (Support-Only Richter-Rogosinski Hull Sign Ambiguity on ND & MN — Zero Axioms):
-- statement:
--   Theorem 16 (Support-Only Richter-Rogosinski Hull Sign Ambiguity on ND & MN — Zero Axioms):
--       Certifies exact brackets for the support-only 2-point hulls (`[-48.99, +19.62]` on ND,
--       `[-47.30, +18.29]` on MN), strict containment of exact & plug-in values, and `0` in interior.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WindTurbineReversalV2.sam_richter_rogosinski_hulls` from `src/lean/WindTurbineReversalV2.lean` (`ARR-2026-76FTWW50T38K2RSY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Distributional Envelopes, Continuum Quadratic Moment Duality, Scarf Curvature Bounds, and a 37-Site U.S. Census of Wind-Turbine Ranking Reversals", AIRR.SCIENCE record ARR-2026-76FTWW50T38K2RSY, https://airr.science/papers/ARR-2026-76FTWW50T38K2RSY/ (DOI: 10.5281/zenodo.24658543) — src/lean/WindTurbineReversalV2.lean#L719-L730

import Definitions.hex_ba.hex_35.Def_WindTurbineReversalV2_8K2RSY

open WindTurbineReversalV2

theorem WindTurbineReversalV2.sam_richter_rogosinski_hulls :
    qLt ⟨-4899, 100, by decide⟩ qNdHullLo ∧ qLt qNdHullLo ⟨-4898, 100, by decide⟩ ∧
    qLt ⟨1962, 100, by decide⟩ qNdHullHi ∧ qLt qNdHullHi ⟨1963, 100, by decide⟩ ∧
    qLt qNdHullLo qNdExact ∧ qLt qNdExact ⟨0, 1, by decide⟩ ∧ qLt ⟨0, 1, by decide⟩ qNdPlug ∧ qLt qNdPlug qNdHullHi ∧
    qLt ⟨-4730, 100, by decide⟩ qMnHullLo ∧ qLt qMnHullLo ⟨-4729, 100, by decide⟩ ∧
    qLt ⟨1829, 100, by decide⟩ qMnHullHi ∧ qLt qMnHullHi ⟨1830, 100, by decide⟩ ∧
    qLt qMnHullLo qMnExact ∧ qLt qMnExact ⟨0, 1, by decide⟩ ∧ qLt ⟨0, 1, by decide⟩ qMnPlug ∧ qLt qMnPlug qMnHullHi := by sorry
