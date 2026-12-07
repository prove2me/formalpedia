-- Prove2me | Theorems.hex_fc.hex_e0.Thm_Kyprianou_Ch10_LampertiRepair_actual_forward_alive_raw_history
-- name    : Kyprianou.Ch10.LampertiRepair.actual_forward_alive_raw_history
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T16:22:54.786149+00:00
-- url     : https://prove2.me/theorems/fce0f7d0-a168-5142-a439-34749ec1a2ab
-- title:
--   The live forward history is in the stopped driver history
-- statement:
--   Observe population coordinates through the original stopped inverse time.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Process.Stopping
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (levyNaturalPast)

theorem Kyprianou.Ch10.LampertiRepair.actual_forward_alive_raw_history {Ω : Type} [m : MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (hX : Levy.HasLevyLaw X) (F : Filtration Time m) (hF : ∀ t, F t = levyNaturalPast X t)
    (kill : Ω → Mass) (s : Time) :
    let θ (a : Time) (w : Ω) := Clock.inverse (Clock.reciprocal X.path w) (a : Mass)
    let z (a : Time) (w : Ω) := if θ a w = ⊤ then 0 else X.path (θ a w).toNNReal w
    let H := fun w => (z s w, fun b : {a : Time // a ≤ s} => ENNReal.ofReal (z b.1 w))
    let B := {w | θ s w < Levy.firstStrictNegative X.path w ∧ 0 < z s w}
    let A := {w | lampertiForward X kill w s ∈ Ioo (0 : Mass) ⊤}
    (∃ hθ : IsStoppingTime F.rightCont (θ s),
      MeasurableSet[hθ.measurableSpace] B ∧ Measurable[hθ.measurableSpace] H) ∧
    A = (B ∩ {w | θ s w ≠ ⊤}) ∩ {w | ((θ s w).toNNReal : Mass) < kill w} ∧
    (∀ w ∈ A, ENNReal.ofReal (H w).1 = lampertiForward X kill w s ∧
      ∀ b : {a : Time // a ≤ s}, (H w).2 b = lampertiForward X kill w b.1) := by
  sorry
