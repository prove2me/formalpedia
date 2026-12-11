-- Prove2me | Theorems.hex_e6.hex_12.Thm_Mata2024_Bridges_weightedSplicedInjectionFinite
-- name    : Mata2024.Bridges.weightedSplicedInjectionFinite
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:40:45.583951+00:00
-- url     : https://prove2.me/theorems/e6124487-b6a5-5548-a59f-e4c1ac9f3b72
-- title:
--   Weighted Spliced Injection Finite
-- statement:
--   Weighted Spliced Injection Finite. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.weightedSplicedInjectionFinite {A : Type} [MeasurableSpace A] (μ : Measure A) [IsFiniteMeasure μ]
    (w y : A→ℝ) (hw : Measurable w) (hy : Measurable y) (h0 : ∀ a,0 ≤ w a) (h1 : ∀ a,w a≤1)
    (hi : Integrable (fun a => w a*|y a|) μ)
    (R : A→ℝ≥0∞) (C : ℝ) (hR : ∀ a,R a ≤ ENNReal.ofReal (C+|y a|)) :
    (∫⁻ a,ENNReal.ofReal (w a)*R a ∂μ) < ⊤ := by sorry
