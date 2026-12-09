-- Prove2me | Theorems.hex_f2.hex_3d.Thm_Renaud2019_Parisian_Bridges_m4BellmanStepExpectation
-- name    : Renaud2019.Parisian.Bridges.m4BellmanStepExpectation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T03:09:55.877057+00:00
-- url     : https://prove2.me/theorems/f23db97f-dc7f-54d6-aa8d-e0146b71c810
-- title:
--   Bellman step expectation
-- statement:
--   For an arbitrary current action and history weight, the continuation bound follows by integrating the pointwise envelope and using the single conditional transition identity.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

open MeasureTheory
open scoped ENNReal
set_option autoImplicit false

/-- For an arbitrary current action and history weight, the continuation
bound follows by integrating the pointwise envelope and using the single
conditional transition identity. -/

theorem Renaud2019.Parisian.Bridges.m4BellmanStepExpectation {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) (w d : Ω → ℝ≥0∞) (Z : Ω → E)
    (H now : E → ℝ≥0∞) (future : Ω → ℝ≥0∞)
    (hd : Measurable (fun ω => w ω*d ω))
    (hK : (∫⁻ ω, future ω ∂P) = ∫⁻ ω, w ω*H (Z ω) ∂P)
    (hEnv : ∀ ω, d ω+H (Z ω) ≤ now (Z ω)) :
    (∫⁻ ω, w ω*d ω+future ω ∂P) ≤ ∫⁻ ω, w ω*now (Z ω) ∂P := by sorry
