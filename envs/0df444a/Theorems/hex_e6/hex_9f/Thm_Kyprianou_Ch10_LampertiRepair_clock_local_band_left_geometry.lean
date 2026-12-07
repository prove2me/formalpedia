-- Prove2me | Theorems.hex_e6.hex_9f.Thm_Kyprianou_Ch10_LampertiRepair_clock_local_band_left_geometry
-- name    : Kyprianou.Ch10.LampertiRepair.clock_local_band_left_geometry
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T16:49:21.323486+00:00
-- url     : https://prove2.me/theorems/e69fc1ed-84fd-5728-ba20-291abc09e966
-- title:
--   The true inverse in a positive physical band has exact left geometry
-- statement:
--   A clipped positive finite primitive agrees with the actual clock and takes the exact target at the genuine inverse.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.LeftRightNhds
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.clock_local_band_left_geometry {Ω : Type} (Y : Time → Ω → Mass) (w : Ω)
    (hY : Measurable (fun t => Y t w)) (b d D : Time)
    (hd : 0 < d) (hdD : d ≤ D)
    (hBand : ∀ t ≤ b, (d : Mass) ≤ Y t w ∧ Y t w ≤ (D : Mass))
    (u : Time) (hu : 0 < u) (hub : (u : Mass) < Clock.occupation Y w b) :
    let A := Clock.occupation Y w
    let a := (Clock.inverse A (u : Mass)).toNNReal
    0 < a ∧ a < b ∧ A a = (u : Mass) ∧ (∀ r < a, A r < (u : Mass)) ∧
      Tendsto A (𝓝[<] a) (𝓝 (u : Mass)) := by
  sorry
