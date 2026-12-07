-- Prove2me | Theorems.hex_e9.hex_2e.Thm_Kyprianou_Ch10_ProgenyClock_restricted_progeny_discount_real_integral
-- name    : Kyprianou.Ch10.ProgenyClock.restricted_progeny_discount_real_integral
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T17:20:37.703176+00:00
-- url     : https://prove2.me/theorems/e92e4cc5-8e96-58ac-8c67-a1e7d9abace5
-- title:
--   The restricted progeny discount integral agrees with the real exit reward integral
-- statement:
--   Match the extended and real discount and convert the nonnegative integral on the event using its indicator.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Definitions.hex_55.hex_12.Def_Kyprianou_Ch10_ProgenyExitRepairV3
import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10 Kyprianou.Ch08 Kyprianou.Ch08.StageB
open Kyprianou.Ch10.StageD (upcross extinction IsScaleFunction MechanismGrows scaleZ extendedProgenyLaplace)
open Kyprianou.Ch10.StageDExercises (firstAbove firstBelow)
open Kyprianou.Ch10.Bridges (stoppedProgenyV3)

theorem Kyprianou.Ch10.ProgenyClock.restricted_progeny_discount_real_integral {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (q : Time) (τ : Ω → Mass) (E : Set Ω)
    (hτ : Measurable τ) (hE : MeasurableSet E) :
    (∫⁻ w in E, extendedProgenyLaplace q (τ w) ∂P).toReal =
      ∫ w, E.indicator (fun v => discountedAt (q : ℝ) (show WithTop Time from τ v)) w ∂P := by
  sorry
