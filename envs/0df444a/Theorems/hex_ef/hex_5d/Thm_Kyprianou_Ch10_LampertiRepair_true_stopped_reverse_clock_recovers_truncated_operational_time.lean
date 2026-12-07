-- Prove2me | Theorems.hex_ef.hex_5d.Thm_Kyprianou_Ch10_LampertiRepair_true_stopped_reverse_clock_recovers_truncated_operational_time
-- name    : Kyprianou.Ch10.LampertiRepair.true_stopped_reverse_clock_recovers_truncated_operational_time
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T06:49:42.880695+00:00
-- url     : https://prove2.me/theorems/ef5d84b2-386b-533d-8cfb-00e22ace7aaf
-- title:
--   The true stopped reverse clock recovers operational time up to the exit
-- statement:
--   Before the local exit, the actual population occupation equals its strictly increasing clipped primitive. Evaluating that clock at its stopped inverse gives the requested level capped at the occupation of the exit.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Order.Hom.Set
import Mathlib.Topology.Order.IntermediateValue

open MeasureTheory Set Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.true_stopped_reverse_clock_recovers_truncated_operational_time
    {Ω : Type*} (Y : Time → Ω → Mass) (w : Ω)
    (clip : ℝ → ℝ≥0) (b : Time) (hclip : Measurable clip)
    (hi : ∀ a z : ℝ, IntervalIntegrable (fun r => (clip r : ℝ)) volume a z)
    (δ : ℝ) (hδ : 0 < δ) (hpos : ∀ r, δ ≤ (clip r : ℝ))
    (hAgree : ∀ r ∈ Ioo (0 : ℝ) (b : ℝ), Y r.toNNReal w = clip r)
    (u : Time) :
    Clock.occupation Y w
      (min (Clock.inverse (Clock.occupation Y w) (u : Mass)) (b : Mass)).toNNReal =
      min (u : Mass) (Clock.occupation Y w b) := by sorry
