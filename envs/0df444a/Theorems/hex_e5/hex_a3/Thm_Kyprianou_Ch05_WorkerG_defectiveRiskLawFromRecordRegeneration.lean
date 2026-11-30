-- Prove2me | Theorems.hex_e5.hex_a3.Thm_Kyprianou_Ch05_WorkerG_defectiveRiskLawFromRecordRegeneration
-- name    : Kyprianou.Ch05.WorkerG.defectiveRiskLawFromRecordRegeneration
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T15:48:31.812359+00:00
-- url     : https://prove2.me/theorems/e5a3847c-0b6f-53d8-9487-0961f3a32e64
-- title:
--   Defective risk law from record regeneration
-- statement:
--   Assemble the full physical defective risk kernel from local record regeneration and actual path geometry. All remaining process-specific obligations are named explicitly.
-- source:
--   Kyprianou (2006), Exercise 5.2; source-bound defective ladder-record renewal proof

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.AEDisjoint
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.AEMeasurable
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Definitions.hex_c0.hex_c9.Def_Kyprianou_Ch05_RenewalEpochProcess
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_42.hex_f5.Def_Kyprianou_Ch05_RiskConditionalPassage

open MeasureTheory Set Filter Function
open scoped ENNReal NNReal
set_option autoImplicit false
open MeasureTheory Set Filter
open Set MeasureTheory
open scoped NNReal ENNReal
open scoped ENNReal NNReal Topology
open Kyprianou.Ch05
attribute [local instance] Classical.propDecidable

theorem Kyprianou.Ch05.WorkerG.defectiveRiskLawFromRecordRegeneration
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : NNReal → Ω → ℝ) (F : Measure ℝ) [IsProbabilityMeasure F]
    (r : ENNReal) (hr : r < 1)
    (T : ℕ → Ω → NNReal) (S J : ℕ → Ω → ℝ) (D : ℕ → Set Ω)
    (hmS : ∀ n, Measurable (S n)) (hmJ : ∀ n, Measurable (J n))
    (hmD : ∀ n, MeasurableSet (D n))
    (hD0 : D 0 = univ) (hAnti : Antitone D) (hS0 : S 0 =ᵐ[P] fun _ => 0)
    (hAdd : ∀ n, S (n+1) =ᵐ[P.restrict (D (n+1))]
      fun w => S n w + J n w)
    (hStep : ∀ n,
      (P.restrict (D (n+1))).map (fun w => (S n w, J n w)) =
      (r • (P.restrict (D n)).map (S n)).prod F)
    (hMono : ∀ᵐ w ∂P, Monotone (fun n => S n w))
    (hGeom : ∀ᵐ w ∂P,
      (∀ n, Y (T n w) w = S n w) ∧
      (∀ n, w ∈ D (n+1) → T n w < T (n+1) w ∧
        ∀ t, t < T (n+1) w → Y t w ≤ S n w) ∧
      (∀ n, w ∈ D n → w ∉ D (n+1) → ∀ t, Y t w ≤ S n w))
    (x : ℝ) (hx : 0 < x) (A B : Set ℝ)
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    P {w | PassageFinite Y (fun _ => ⊤) x w ∧
      passageOvershoot Y (fun _ => ⊤) x w ∈ A ∧
      x - runningSupremumBefore Y (passageFiniteTime Y (fun _ => ⊤) x w) w ∈ B} =
    r * renewalJointKernel
      (Measure.sum (fun n : ℕ => r^n • renewalConvolutionPower F n)) F x A B := by sorry
