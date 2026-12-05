-- Prove2me | Theorems.hex_f0.hex_8c.Thm_Kyprianou_Ch08_StageB_nonnegative_killed_occupation_real_integrable_sections
-- name    : Kyprianou.Ch08.StageB.nonnegative_killed_occupation_real_integrable_sections
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:48:04.352897+00:00
-- url     : https://prove2.me/theorems/f08c8847-0b51-5e53-9740-9f4a10eb4ca8
-- title:
--   Real killed occupation transport for integrable sections
-- statement:
--   Lift a setwise killed occupation law to any nonnegative real reward that is integrable both for the occupation measure and in each time section, without requiring a uniform bounded reward.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Theorems.hex_04.hex_df.Thm_Kyprianou_Ch08_StageB_killed_occupation_lintegral_transport
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Prod

set_option autoImplicit false
open Set MeasureTheory Kyprianou.Ch08.StageB
open scoped NNReal ENNReal

theorem Kyprianou.Ch08.StageB.nonnegative_killed_occupation_real_integrable_sections {T Ω E : Type} [MeasurableSpace T] [MeasurableSpace Ω]
    [MeasurableSpace E] (μ : Measure T) (P : Measure Ω) [IsFiniteMeasure P] (U : Measure E)
    (Y : T × Ω → E) (C : Set (T × Ω)) (k : T → ℝ)
    (hY : Measurable Y) (hC : MeasurableSet C) (hk : Measurable k) (hkn : 0 ≤ k)
    (hU : ∀ A : Set E, MeasurableSet A → U A =
      ∫⁻ t, ENNReal.ofReal (k t) * P {w | (t,w) ∈ C ∧ Y (t,w) ∈ A} ∂μ)
    (f : E → ℝ) (hf : Measurable f) (hfn : 0 ≤ f) (hfi : Integrable f U)
    (hSection : ∀ t, Integrable (fun w => f (Y (t,w))) P) :
    let g := fun t => k t * ∫ w in {w | (t,w) ∈ C}, f (Y (t,w)) ∂P
    Integrable g μ ∧ (∫ t, g t ∂μ) = ∫ y, f y ∂U := by sorry
