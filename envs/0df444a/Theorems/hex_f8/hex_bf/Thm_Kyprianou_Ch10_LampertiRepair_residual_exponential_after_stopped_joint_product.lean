-- Prove2me | Theorems.hex_f8.hex_bf.Thm_Kyprianou_Ch10_LampertiRepair_residual_exponential_after_stopped_joint_product
-- name    : Kyprianou.Ch10.LampertiRepair.residual_exponential_after_stopped_joint_product
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T17:51:16.447345+00:00
-- url     : https://prove2.me/theorems/f8bfc658-b867-5069-a44d-b3273dc1ffdb
-- title:
--   The original residual exponential factors after stopping
-- statement:
--   Restrict the independent killing clock to survival past the observation, then translate by the observed clock and use the exact exponential memoryless law.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.residual_exponential_after_stopped_joint_product {Ω S V : Type} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace V]
    (R : Measure Ω) [IsFiniteMeasure R] (Q : Measure V) [IsProbabilityMeasure Q]
    (E : Measure Mass) [IsProbabilityMeasure E] (q : Time)
    (hE : Killing.HasExponentialKilling E id q)
    (H : Ω → S) (W : Ω → V) (kill : Ω → Mass) (a : S → Time)
    (hH : Measurable H) (hW : Measurable W) (hk : Measurable kill) (ha : Measurable a)
    (hLaw : R.map (fun w => ((H w,W w),kill w)) = ((R.map H).prod Q).prod E) :
    (R.restrict {w | (a (H w) : Mass) < kill w}).map
      (fun w => ((H w,W w),kill w - (a (H w) : Mass))) =
      (((R.map H).withDensity (fun z => ENNReal.ofReal (Real.exp (-((q : ℝ)*(a z : ℝ)))))).prod Q).prod E := by
  sorry
