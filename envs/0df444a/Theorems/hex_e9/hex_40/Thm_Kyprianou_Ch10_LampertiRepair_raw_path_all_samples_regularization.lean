-- Prove2me | Theorems.hex_e9.hex_40.Thm_Kyprianou_Ch10_LampertiRepair_raw_path_all_samples_regularization
-- name    : Kyprianou.Ch10.LampertiRepair.raw_path_all_samples_regularization
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T14:48:27.671771+00:00
-- url     : https://prove2.me/theorems/e940dd59-cae3-564a-bcd4-c876a3f85138
-- title:
--   An almost surely regular real path has an all-sample measurable version
-- statement:
--   Replace the path on a single measurable null cover by its constant initial state, and choose the good left limits on its complement.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.LeftRightNhds

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.raw_path_all_samples_regularization {D : Type*} [MeasurableSpace D] (P : Measure D)
    (X : ℝ≥0 → D → ℝ) (x : ℝ) (hX : ∀ t, Measurable (X t))
    (hGood : ∀ᵐ w ∂P, (∀ t, ContinuousWithinAt (fun s => X s w) (Ici t) t) ∧
      ∀ t : ℝ≥0, 0 < t → ∃ l : ℝ, Tendsto (fun s => X s w) (𝓝[<] t) (𝓝 l) ∧ l ≤ X t w) :
    ∃ (Y Yleft : ℝ≥0 → D → ℝ),
      (∀ t, Measurable (Y t)) ∧ (∀ᵐ w ∂P, ∀ t, Y t w = X t w) ∧
      (∀ w t, ContinuousWithinAt (fun s => Y s w) (Ici t) t) ∧
      ∀ w (t : ℝ≥0), 0 < t →
        Tendsto (fun s => Y s w) (𝓝[<] t) (𝓝 (Yleft t w)) ∧ Yleft t w ≤ Y t w := by sorry
