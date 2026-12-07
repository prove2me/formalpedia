-- Prove2me | Theorems.hex_e1.hex_54.Thm_Kyprianou_Ch10_LampertiRepair_actual_forward_capped_compensated_bound
-- name    : Kyprianou.Ch10.LampertiRepair.actual_forward_capped_compensated_bound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T15:47:52.584622+00:00
-- url     : https://prove2.me/theorems/e154a647-f5b0-5391-84b4-cdf46b00a1e8
-- title:
--   Bound for the original capped forward compensator
-- statement:
--   At physical times bounded by the actual inverse occupation clock, the killed driver compensated exponential has a uniform budget bound.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch10

theorem Kyprianou.Ch10.LampertiRepair.actual_forward_capped_compensated_bound {Ω : Type} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (hX : Levy.HasLevyLaw X) (w : Ω) (h0 : 0 ≤ X.path 0 w)
    (hm : Measurable (fun r : Time => X.path r w))
    (kill : Mass) (u t q : Time) (hq : 0 < (q : ℝ)) (ψ : ℝ)
    (ht : (t : Mass) ≤ Clock.inverse (Clock.reciprocal X.path w) (u : Mass)) :
    let L (r : Time) :=
      if (r : Mass) < kill then Real.exp (-((q : ℝ)*X.path r w)) else 0
    |L t - ψ * (∫ r in Ioc (0 : ℝ) (t : ℝ), L (Real.toNNReal r))| ≤
      1 + |ψ| *((q : ℝ)⁻¹*(u : ℝ)) := by
  sorry
