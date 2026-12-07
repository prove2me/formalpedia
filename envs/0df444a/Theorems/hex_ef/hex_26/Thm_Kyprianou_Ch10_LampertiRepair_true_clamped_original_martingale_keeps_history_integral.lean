-- Prove2me | Theorems.hex_ef.hex_26.Thm_Kyprianou_Ch10_LampertiRepair_true_clamped_original_martingale_keeps_history_integral
-- name    : Kyprianou.Ch10.LampertiRepair.true_clamped_original_martingale_keeps_history_integral
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T08:15:06.485591+00:00
-- url     : https://prove2.me/theorems/ef264e8f-c130-5139-b822-cb5985ed7cc3
-- title:
--   A true clamped martingale preserves conditional expectation in the original history
-- statement:
--   Partition the actual earlier test event into paths stopped before its time and those not yet stopped. Values agree on the first part; conditional optional sampling at exact bounded stops applies on the second.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 650000

theorem Kyprianou.Ch10.LampertiRepair.true_clamped_original_martingale_keeps_history_integral
    {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration Time m) (M : Time → Ω → ℝ)
    (hM : Martingale M F P)
    (hR : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun s => M s w) (Ici t) t)
    (B : Time → ℝ) (hDom : ∀ a : Time, ∀ᵐ w ∂P, ∀ t ≤ a, ‖M t w‖ ≤ B a)
    (θ : Ω → Mass) (hθ : IsStoppingTime F θ)
    : ∃ W : Time → Ω → ℝ, StronglyAdapted F W ∧
      (∀ a, Integrable (W a) P) ∧
      (∀ᵐ w ∂P, ∀ a : Time, W a w = M (min (a : Mass) (θ w)).toNNReal w) ∧
      ∀ a b : Time, a ≤ b → ∀ A : Set Ω, MeasurableSet[F a] A →
        (∫ w in A, W a w ∂P) = ∫ w in A, W b w ∂P := by sorry
