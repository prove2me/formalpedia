-- Prove2me | Theorems.hex_ff.hex_6d.Thm_Kyprianou_Ch10_Bridges_levy_clamped_path_jointly_measurable_in_history
-- name    : Kyprianou.Ch10.Bridges.levy_clamped_path_jointly_measurable_in_history
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T22:08:17.951936+00:00
-- url     : https://prove2.me/theorems/ff6d1422-9062-56be-b81b-e340993b29b9
-- title:
--   Past-measurable clamped Lévy evaluation is jointly measurable
-- statement:
--   Approximate time by right dyadics clipped at the same horizon. All sampled values lie in the observed history.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Prod

set_option autoImplicit false
set_option maxHeartbeats 550000
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (levyNaturalPast)

theorem Kyprianou.Ch10.Bridges.levy_clamped_path_jointly_measurable_in_history
    {Ω : Type*} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (hX : Levy.HasLevyLaw X) (r : Time) :
    @Measurable (Time × Ω) ℝ
      (@MeasurableSpace.prod Time Ω inferInstance (levyNaturalPast X r))
      inferInstance (fun p => X.path (min p.1 r) p.2) := by sorry
