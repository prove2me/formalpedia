-- Prove2me | Theorems.hex_ea.hex_69.Thm_noKillingLadderHasOriginNormalizedIndependentModelV1
-- name    : noKillingLadderHasOriginNormalizedIndependentModelV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T22:50:38.530343+00:00
-- url     : https://prove2.me/theorems/ea697b0b-4296-580a-8f34-600939929da5
-- title:
--   The never-killed ladder has an origin-normalized independent infinite-lifetime model
-- statement:
--   When an actual bivariate ladder never dies almost surely, making the subordinator start at zero pointwise and assigning constant infinite lifetime gives exactly the same raw stopped path and lifetime law.
-- source:
--   Kyprianou (2006), Chapter 7, Exercise 7.5

import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Definitions.hex_c3.hex_a8.Def_Kyprianou_Ch06_BivariateSubordinator
open Set Filter MeasureTheory ProbabilityTheory Kyprianou.Ch06
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem noKillingLadderHasOriginNormalizedIndependentModelV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : Ω → WithTop NNReal) (Y : NNReal → Ω → NNReal × NNReal)
    (hInf : ∀ᵐ w ∂P, D w = ⊤) (hY : IsBivariateSubordinator P Y) :
    let Z (t : NNReal) (w : Ω) := if t=0 then (0,0) else Y t w
    let E : Ω → WithTop NNReal := fun _ => ⊤
    IsBivariateSubordinator P Z ∧ (∀ w, Z 0 w = (0,0)) ∧ Measurable E ∧
      (∀ t : NNReal, P {w | (t:WithTop NNReal) < E w} =
        ENNReal.ofReal (Real.exp (-(0:ℝ)*(t:ℝ)))) ∧
      IndepFun E (fun w t => Z t w) P ∧
      Measure.map (fun w => (D w,fun t : NNReal =>
        if (t:WithTop NNReal) < D w then
          (((Y t w).1:WithTop NNReal),((Y t w).2:WithTop NNReal)) else (⊤,⊤))) P =
      Measure.map (fun w => (E w,fun t : NNReal =>
        if (t:WithTop NNReal) < E w then
          (((Z t w).1:WithTop NNReal),((Z t w).2:WithTop NNReal)) else (⊤,⊤))) P := by sorry
