-- Prove2me | Theorems.hex_f1.hex_0f.Thm_Mata2024_Bridges_finiteConditionedCash
-- name    : Mata2024.Bridges.finiteConditionedCash
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:46:36.258496+00:00
-- url     : https://prove2.me/theorems/f10f48e9-c8ab-55aa-a11c-f0922fb30771
-- title:
--   FiniteConditionedCash
-- statement:
--   Exact Lean-checked support for the regime-switching proof.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.finiteConditionedCash {Ω A U : Type} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace U]
    (P : Measure Ω) (T : Set Ω)
    (μ : Measure A) (ν : Measure U) [SFinite ν]
    (X : Ω→A×U) (hX : Measurable X) (hLaw : (P.restrict T).map X = μ.prod ν)
    (w : A→ℝ≥0∞) (hw : Measurable w) (hW : ∀ a, 0 < w a)
    (F : A×U→ℝ≥0∞) (hF : Measurable F)
    (h : (∫⁻ ω in T,w (X ω).1*F (X ω) ∂P) < ⊤) :
    ∀ᵐ a ∂μ, (∫⁻ u,F (a,u) ∂ν) < ⊤ := by sorry
