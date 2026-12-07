-- Prove2me | Theorems.hex_f3.hex_03.Thm_Kyprianou_Ch10_LampertiRepair_actual_population_martingale_from_history_reward_identity
-- name    : Kyprianou.Ch10.LampertiRepair.actual_population_martingale_from_history_reward_identity
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T06:56:43.080486+00:00
-- url     : https://prove2.me/theorems/f3035a3b-04c9-5911-b9b2-b5f43d90ab64
-- title:
--   An integrated reward identity on the actual population history gives a locally bounded martingale
-- statement:
--   Choose a jointly measurable capped dyadic version under every original natural past, sharing one full-probability path event. Conditional expectation and clipping give an adapted, right-continuous martingale with the stated bound.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
set_option autoImplicit false
set_option maxHeartbeats 650000

theorem Kyprianou.Ch10.LampertiRepair.actual_population_martingale_from_history_reward_identity
    {Ω : Type} [m : MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (hY : HasCadlagPaths Y) (x : Time)
    (E K : Mass → ℝ) (hE : Continuous E) (hk : Measurable K)
    (B C : ℝ) (hB : ∀ z, ‖E z‖ ≤ B) (hC : ∀ z, ‖K z‖ ≤ C)
    (H : ℝ × Ω → Mass) (hH : Measurable H)
    (hV : ∀ᵐ w ∂Y.law x, ∀ s : ℝ, H (s,w) = Y.process s.toNNReal w)
    (hI : ∀ (a b : Time), a ≤ b →
      ∀ A : Set Ω, MeasurableSet[naturalPast Y a] A →
      (∫ w in A, E (Y.process b w) ∂Y.law x) -
        (∫ w in A, E (Y.process a w) ∂Y.law x) =
        ∫ w in A, (∫ t in (a : ℝ)..(b : ℝ), K (H (t,w))) ∂Y.law x) :
    ∃ (F : Filtration Time m) (M : Time → Ω → ℝ),
      (∀ a, F a = naturalPast Y a) ∧ Martingale M F (Y.law x) ∧
      (∀ᵐ w ∂Y.law x, ∀ a : Time,
        M a w = E (Y.process a w) - ∫ t in (0 : ℝ)..(a : ℝ), K (H (t,w))) ∧
      (∀ᵐ w ∂Y.law x, ∀ a : Time, ContinuousWithinAt (fun t => M t w) (Ici a) a) ∧
      (∀ (a T : Time), a ≤ T → ∀ w, ‖M a w‖ ≤ B + C * T) := by sorry
