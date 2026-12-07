-- Prove2me | Theorems.hex_fe.hex_ba.Thm_Kyprianou_Ch10_LampertiRepair_clipped_operational_clock_has_signed_substitution
-- name    : Kyprianou.Ch10.LampertiRepair.clipped_operational_clock_has_signed_substitution
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T05:49:58.842026+00:00
-- url     : https://prove2.me/theorems/feba8db2-b88d-5bde-a7f0-b3bbc24b5242
-- title:
--   A strictly positive clipped Lamperti clock transports signed time integrals
-- statement:
--   A positive local lower bound makes the clipped occupation primitive invertible. The weighted physical-time measure pushes forward to Lebesgue measure in operational time, so the equality also holds for signed measurable rewards.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.Hom.Set
import Mathlib.Topology.Order.IntermediateValue

open MeasureTheory Set
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.clipped_operational_clock_has_signed_substitution
    (w : ℝ → ℝ≥0) (hw : Measurable w)
    (hi : ∀ a b : ℝ, IntervalIntegrable (fun r => (w r : ℝ)) volume a b)
    (δ : ℝ) (hδ : 0 < δ) (hpos : ∀ r, δ ≤ (w r : ℝ)) :
    ∃ inv : ℝ → ℝ, Measurable inv ∧ StrictMono inv ∧
      (∀ t, inv (∫ r in 0..t, (w r : ℝ)) = t) ∧
      (∀ u, (∫ r in 0..inv u, (w r : ℝ)) = u) ∧
      (∀ (f : ℝ → ℝ) (_ : Measurable f) (b : ℝ) (_ : 0 ≤ b),
        (∫ r in Ioc 0 b, (w r : ℝ) * f r) =
          ∫ v in Ioc 0 (∫ s in 0..b, (w s : ℝ)), f (inv v)) := by sorry
