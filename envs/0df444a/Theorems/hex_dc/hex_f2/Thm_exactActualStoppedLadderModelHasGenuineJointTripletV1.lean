-- Prove2me | Theorems.hex_dc.hex_f2.Thm_exactActualStoppedLadderModelHasGenuineJointTripletV1
-- name    : exactActualStoppedLadderModelHasGenuineJointTripletV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T00:06:47.134544+00:00
-- url     : https://prove2.me/theorems/dcf2a199-e567-5624-a989-57d692025973
-- title:
--   An exact actual stopped-ladder model has a genuine joint jump triplet
-- statement:
--   A genuine normalized bivariate subordinator with independent exponential or infinite lifetime matching the whole actual stopped law has a killed drift and joint Lévy measure, with no atom at the origin.
-- source:
--   Kyprianou (2006), Chapter 7, Exercise 7.5

import Theorems.hex_1f.hex_79.Thm_exactActualStoppedLadderModelHasIdentifiedKilledTransformV1
import Mathlib.Probability.Independence.Integration
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Theorems.hex_1a.hex_97.Thm_bivariateLifetimeModelJointLaplaceGivesGenuineTripletAndScalarLawsV1
import Mathlib.MeasureTheory.Constructions.Pi
open Set Filter MeasureTheory ProbabilityTheory Kyprianou.Ch06
open scoped NNReal Topology ENNReal Classical
set_option autoImplicit false

theorem exactActualStoppedLadderModelHasGenuineJointTripletV1
    {Ω Γ : Type} [MeasurableSpace Ω] [MeasurableSpace Γ]
    (P : Measure Ω) (Q : Measure Γ) [IsProbabilityMeasure Q]
    (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal)
    (Z : NNReal → Γ → NNReal × NNReal) (E : Γ → WithTop NNReal)
    (hM : ∀ᵐ w ∂P, ∀ t, 0 ≤ runningMaximum X t w)
    (hZ : IsBivariateSubordinator Q Z) (hZero : ∀ w, Z 0 w = (0,0))
    (hE : Measurable E) (η : ℝ) (hη : 0 ≤ η)
    (hE0 : η = 0 → ∀ w, E w = ⊤)
    (hInd : IndepFun E (fun w t => Z t w) Q)
    (hS : ∀ t : NNReal, Q {w | (t:WithTop NNReal) < E w} =
      ENNReal.ofReal (Real.exp (-η*(t:ℝ))))
    (κ : ℂ → ℂ → ℂ)
    (hC : ContinuousOn (fun z : ℂ × ℂ => κ z.1 z.2)
      {z : ℂ × ℂ | 0 ≤ z.1.re ∧ 0 ≤ z.2.re})
    (hκ : ∀ (a b : ℂ), 0 ≤ a.re → 0 ≤ b.re → ∀ s : NNReal,
      (∫ w, let t := inverseLocalTime L s w
        if t = ⊤ then (0:ℂ) else Complex.exp (-
          (a*(↑((t.untopD 0:NNReal):ℝ):ℂ)+
           b*(↑(runningMaximum X (t.untopD 0) w):ℂ))) ∂P) =
        Complex.exp (-(↑(s:ℝ):ℂ)*κ a b)) :
    let D (w : Ω) := sSup ((fun t : NNReal => (L t w:WithTop NNReal)) '' univ)
    let Y (t : NNReal) (w : Ω) := ((inverseLocalTime L t w).untopD 0,
      (runningMaximum X ((inverseLocalTime L t w).untopD 0) w).toNNReal)
    let A (w : Ω) (t : NNReal) : WithTop NNReal × WithTop NNReal :=
      if (t:WithTop NNReal) < D w then (((Y t w).1:WithTop NNReal),((Y t w).2:WithTop NNReal))
      else (⊤,⊤)
    let B (w : Γ) (t : NNReal) : WithTop NNReal × WithTop NNReal :=
      if (t:WithTop NNReal) < E w then (((Z t w).1:WithTop NNReal),((Z t w).2:WithTop NNReal))
      else (⊤,⊤)
    Measurable A → Measure.map A P = Measure.map B Q →
    ∃ (dT dH : ℝ) (Pi : Measure (ℝ × ℝ)), Pi {(0,0)} = 0 ∧
      Kyprianou.Ch05.IsKilledBivariateSubordinator Q
        (fun t w => ((Z t w).1:ℝ)) (fun t w => ((Z t w).2:ℝ)) E η dT dH Pi := by sorry
