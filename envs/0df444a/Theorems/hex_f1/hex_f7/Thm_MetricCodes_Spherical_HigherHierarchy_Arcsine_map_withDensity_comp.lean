-- Prove2me | Theorems.hex_f1.hex_f7.Thm_MetricCodes_Spherical_HigherHierarchy_Arcsine_map_withDensity_comp
-- name    : MetricCodes.Spherical.HigherHierarchy.Arcsine.map_withDensity_comp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:55:30.752311+00:00
-- url     : https://prove2.me/theorems/f1f7b6fb-9221-4176-979b-097e4b0a6423
-- title:
--   MetricCodes.Spherical.HigherHierarchy.Arcsine.map_withDensity_comp
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | MetricCodes | external Lean 4.33.1 validation; bundle SHA256 71efd718b78c759bacc3930a694e994b71f3298c205f9195221b6370cac788b3

import Definitions.hex_6a.hex_34.Def_SpherePacking
import Definitions.hex_f4.hex_9b.Def_MetricCodes
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false
open MetricCodes
open MetricCodes.Spherical
open MetricCodes.Spherical.HigherHierarchy
noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Interval
open MetricCodes.Spherical.HigherHierarchy.Arcsine

theorem MetricCodes.Spherical.HigherHierarchy.Arcsine.map_withDensity_comp {μ : Measure ℝ} {f : ℝ → ℝ}
    {w : ℝ → ℝ≥0∞} (hf : Measurable f) (hw : Measurable w) :
    (μ.withDensity (w ∘ f)).map f = (μ.map f).withDensity w := by sorry
