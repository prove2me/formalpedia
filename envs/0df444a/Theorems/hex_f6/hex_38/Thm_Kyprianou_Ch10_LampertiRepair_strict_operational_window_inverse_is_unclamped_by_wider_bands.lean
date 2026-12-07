-- Prove2me | Theorems.hex_f6.hex_38.Thm_Kyprianou_Ch10_LampertiRepair_strict_operational_window_inverse_is_unclamped_by_wider_bands
-- name    : Kyprianou.Ch10.LampertiRepair.strict_operational_window_inverse_is_unclamped_by_wider_bands
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T08:17:14.111286+00:00
-- url     : https://prove2.me/theorems/f638d608-db87-5757-8129-d631cc1abeea
-- title:
--   An actual strict pre-endpoint operational window is unaffected by any wider physical band
-- statement:
--   A strict clock witness occurs before the specified physical time. Any wider band and later physical cap stay beyond that witness, so the stopped and actual inverses agree for all earlier operational levels.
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

theorem Kyprianou.Ch10.LampertiRepair.strict_operational_window_inverse_is_unclamped_by_wider_bands
    {Ω : Type*} (Y : Time → Ω → Mass) (w : Ω) (b : Time)
    (u : Mass) (hu : u < Clock.occupation Y w b)
    (hBand : ∃ d D : Time, 0 < d ∧ ∀ t ≤ b, (d : Mass) < Y t w ∧ Y t w < (D : Mass)) :
    ∃ d D : Time, 0 < d ∧ ∀ (d' D' T : Time), d' ≤ d → D ≤ D' → b ≤ T →
      let stop := min (sInf {t : Mass | t ≠ ⊤ ∧ (Y t.toNNReal w < (d' : Mass) ∨
        (D' : Mass) < Y t.toNNReal w)}) (T : Mass)
      Clock.inverse (Clock.occupation Y w) u < (b : Mass) ∧
        ∀ v ≤ u, min (Clock.inverse (Clock.occupation Y w) v) stop =
          Clock.inverse (Clock.occupation Y w) v := by sorry
