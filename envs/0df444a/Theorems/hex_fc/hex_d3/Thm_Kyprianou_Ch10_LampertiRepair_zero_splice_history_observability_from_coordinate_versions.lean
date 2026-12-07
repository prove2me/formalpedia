-- Prove2me | Theorems.hex_fc.hex_d3.Thm_Kyprianou_Ch10_LampertiRepair_zero_splice_history_observability_from_coordinate_versions
-- name    : Kyprianou.Ch10.LampertiRepair.zero_splice_history_observability_from_coordinate_versions
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T09:53:37.470184+00:00
-- url     : https://prove2.me/theorems/fcd3f54c-f333-53af-9530-76f6d3501d85
-- title:
--   Coordinate versions give an earlier-history version of the pre-splice event
-- statement:
--   Take a countable union of earlier rational zero observations and complement it. This tolerates observations that agree only almost surely.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Probability.Process.Filtration
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.zero_splice_history_observability_from_coordinate_versions {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 m) (H V : ℝ≥0 → Ω → ℝ≥0∞)
    (had : ∀ s, Measurable[F s] (V s))
    (hV : ∀ s, V s =ᵐ[P] H s)
    (L : Ω → ℝ≥0∞)
    (hL : ∀ᵐ w ∂P, ∀ s : ℝ≥0, H s w = 0 ↔ L w ≤ (s : ℝ≥0∞))
    (a : ℝ≥0) :
    ∃ B : Set Ω, MeasurableSet[F a] B ∧
        ∀ᵐ w ∂P, w ∈ B ↔ (a : ℝ≥0∞) ≤ L w := by sorry
