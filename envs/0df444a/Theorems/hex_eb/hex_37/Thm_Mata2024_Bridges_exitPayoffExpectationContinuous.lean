-- Prove2me | Theorems.hex_eb.hex_37.Thm_Mata2024_Bridges_exitPayoffExpectationContinuous
-- name    : Mata2024.Bridges.exitPayoffExpectationContinuous
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:42:17.450961+00:00
-- url     : https://prove2.me/theorems/eb3777eb-05f1-56f8-a07f-41558c764115
-- title:
--   ExitPayoffExpectationContinuous
-- statement:
--   Exact checked support for the starting-reserve derivative in Lemma 3.3.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory Set Filter Function
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.exitPayoffExpectationContinuous {A : Type} [MeasurableSpace A] (μ : Measure A) [IsFiniteMeasure μ]
    (T : ℝ→A→ℝ≥0∞) (V : A→ℝ≥0∞) (Y : A→ℝ)
    (hmT : ∀ x,Measurable (T x)) (hmV : Measurable V) (hmY : Measurable Y)
    (f : ℝ→ℝ) (hmf : Measurable f) (C : ℝ) (hf : ∀ y,‖f y‖≤C)
    (x : ℝ) (hx : ∀ᵐ a ∂μ, ContinuousAt (fun y => T y a) x)
    (hV : ∀ᵐ a ∂μ,V a≠T x a) (hc : ∀ᵐ a ∂μ,ContinuousAt f (x+Y a)) :
    ContinuousAt (fun y => ∫ a,if V a<T y a then f (y+Y a) else 0 ∂μ) x := by sorry
