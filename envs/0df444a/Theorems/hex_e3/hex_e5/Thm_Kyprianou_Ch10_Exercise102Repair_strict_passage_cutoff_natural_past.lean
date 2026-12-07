-- Prove2me | Theorems.hex_e3.hex_e5.Thm_Kyprianou_Ch10_Exercise102Repair_strict_passage_cutoff_natural_past
-- name    : Kyprianou.Ch10.Exercise102Repair.strict_passage_cutoff_natural_past
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T01:03:54.167654+00:00
-- url     : https://prove2.me/theorems/e3e5779a-c5eb-53b9-9e7b-9de73eec46e4
-- title:
--   Strict passage into an open set before a time is observable by then
-- statement:
--   Right continuity detects passage at a positive rational coordinate strictly before the time.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (levyNaturalPast)
set_option autoImplicit false

theorem Kyprianou.Ch10.Exercise102Repair.strict_passage_cutoff_natural_past
    {Ω : Type*} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (hX : Levy.HasLevyLaw X) (G : Set ℝ) (hG : IsOpen G) (r : Time) :
    MeasurableSet[levyNaturalPast X r]
      {w | sInf {t : Mass | t ≠ ⊤ ∧ 0 < t ∧ X.path t.toNNReal w ∈ G} < (r : Mass)} := by sorry
