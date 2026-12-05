-- Prove2me | Theorems.hex_f9.hex_81.Thm_Kyprianou_Ch08_StageB_levyNonnegativeMarginalsGiveMonotonePathsV1
-- name    : Kyprianou.Ch08.StageB.levyNonnegativeMarginalsGiveMonotonePathsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:56:54.801539+00:00
-- url     : https://prove2.me/theorems/f9816abb-2c4f-5330-b210-3116c9769958
-- title:
--   Nonnegative Lévy marginals give almost surely nondecreasing paths
-- statement:
--   A càdlàg Lévy process whose one-time marginals are nonnegative almost surely has almost surely nondecreasing paths.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Instances.Rat
import Mathlib.Topology.Instances.NNReal.Lemmas

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

theorem Kyprianou.Ch08.StageB.levyNonnegativeMarginalsGiveMonotonePathsV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P)
    (hnonneg : ∀ t, ∀ᵐ ω ∂P, 0 ≤ X t ω) :
    ∀ᵐ ω ∂P, Monotone (fun t => X t ω) := by sorry
