-- Prove2me | Theorems.hex_fe.hex_dc.Thm_Kyprianou_Ch10_LampertiRepair_conditioned_lamperti_two_way_from_original_comparison
-- name    : Kyprianou.Ch10.LampertiRepair.conditioned_lamperti_two_way_from_original_comparison
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T15:21:46.056839+00:00
-- url     : https://prove2.me/theorems/fedc1de4-abb4-5f29-8aef-e3eb05eb3300
-- title:
--   Both conditioned clocks transfer from the genuine unconditioned population path law
-- statement:
--   Apply the finite-history density under the forward stopping clock; the conditioned reciprocal clock is finite simultaneously and the reverse identity follows by inversion.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Positivity

open MeasureTheory Set Filter Kyprianou.Ch10
open Kyprianou.Ch10.StageDExercises (IsLevyConditioning)
open Kyprianou.Ch10.StageDConditioning (IsPopulationConditioning levyDensity levyNaturalPast)
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.conditioned_lamperti_two_way_from_original_comparison {Ω D : Type} [MeasurableSpace Ω] [MeasurableSpace D]
    (X : Levy.PositiveJumpPaths Ω) (hX : Levy.HasLevyLaw X) (Y : CSBPRaw D)
    (x : Time) (hx : 0 < x)
    (CX : Conditioning.CandidateLaw Ω) (CY : Conditioning.CandidateLaw D)
    (hCX : IsLevyConditioning X x CX) (hCY : IsPopulationConditioning Y 0 x CY)
    (hQX : Conditioning.HasConditionedProbability CX)
    (hQY : Conditioning.HasConditionedProbability CY)
    (hJ : Measurable (fun p : Time × Ω => X.path p.1 p.2))
    (hM : Measurable (fun w : Ω => fun t : Time => lampertiForward X (fun _ => ⊤) w t))
    (hR : ∀ w t, ContinuousWithinAt (lampertiForward X (fun _ => ⊤) w) (Ici t) t)
    (hYC : ∀ᵐ w ∂CY.tilted, ∀ t : Time, ContinuousWithinAt (fun s => Y.process s w) (Ici t) t)
    (hLaw : (X.law (x : ℝ)).map (fun w : Ω => fun t : Time => lampertiForward X (fun _ => ⊤) w t) =
       (Y.law x).map (fun w : D => fun t : Time => Y.process t w)) :
    (CX.tilted.map (fun w : Ω => fun t : Time =>
      ENNReal.ofReal (X.path (Clock.inverse (Clock.reciprocal X.path w) (t : Mass)).toNNReal w)) =
       CY.tilted.map (fun w : D => fun t : Time => Y.process t w)) ∧
    (CY.tilted.map (fun w : D => fun t : Time => encodeKilled (lampertiReverse Y w t)) =
      CX.tilted.map (fun w : Ω => fun t : Time =>
        encodeKilled (Killing.atLifetime X.path (Levy.firstStrictNegative X.path) t w))) := by
  sorry
