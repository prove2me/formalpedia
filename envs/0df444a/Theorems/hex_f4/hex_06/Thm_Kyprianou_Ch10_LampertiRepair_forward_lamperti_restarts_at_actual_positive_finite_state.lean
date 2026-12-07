-- Prove2me | Theorems.hex_f4.hex_06.Thm_Kyprianou_Ch10_LampertiRepair_forward_lamperti_restarts_at_actual_positive_finite_state
-- name    : Kyprianou.Ch10.LampertiRepair.forward_lamperti_restarts_at_actual_positive_finite_state
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T16:49:58.073573+00:00
-- url     : https://prove2.me/theorems/f406edc4-b405-5297-9a0b-2a2424e0d2d8
-- title:
--   The original Lamperti construction restarts at every positive finite observation
-- statement:
--   A positive finite population forces the physical clock to be alive and finite. The restarted reciprocal clock and residual killing calculate its entire future path.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.forward_lamperti_restarts_at_actual_positive_finite_state {Ω : Type} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω) (hX : Levy.HasLevyLaw X)
    (ζ : Ω → Mass) (w : Ω) (s : Time)
    (hm : Measurable (fun r : Time => X.path r w))
    (hAlive : lampertiForward X ζ w s ∈ Ioo (0 : Mass) ⊤) :
    ∃ a : Time,
      Clock.inverse (Clock.reciprocal X.path w) (s : Mass) = (a : Mass) ∧
      (a : Mass) < ζ w ∧ (a : Mass) < Levy.firstStrictNegative X.path w ∧
      0 < X.path a w ∧ Clock.reciprocal X.path w a = (s : Mass) ∧
      ∀ t : Time,
        let B := Clock.reciprocal (fun r => X.path (a+r)) w
        let C := Clock.inverse B (t : Mass)
        let τ := Levy.firstStrictNegative (fun r => X.path (a+r)) w
        let κ := ζ w - (a : Mass)
        lampertiForward X ζ w (s+t) =
          if κ ≠ ⊤ ∧ κ ≤ C then ⊤
          else if τ ≠ ⊤ ∧ τ ≤ C then 0
          else if C = ⊤ then ⊤
          else ENNReal.ofReal (X.path (a+C.toNNReal) w) := by
  sorry
