-- Prove2me | Theorems.hex_fa.hex_23.Thm_NRR_BodySpace_exists_tendsto_points_of_tendsto_nonemptyCompacts
-- name    : NRR.BodySpace.exists_tendsto_points_of_tendsto_nonemptyCompacts
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:14:33.677214+00:00
-- url     : https://prove2.me/theorems/fa23ff8c-2416-55fb-bb82-584cf229bf34
-- title:
--   Body Space: exists tendsto points of tendsto nonempty Compacts
-- statement:
--   Every point of a Hausdorff limit set `C₀` is the limit of a sequence of points drawn from the
--   approximating sets `C m`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/ConvexClosed.lean#L87-L117
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/ConvexClosed.lean#L87-L117

import Mathlib
import Definitions.hex_cb.hex_79.Def_NRR_BodySpace_Topology
import Definitions.hex_40.hex_81.Def_NRR_BodySpace_ConvexClosed
set_option autoImplicit true
open MeasureTheory Metric Filter Topology EMetric
open NRR.Geometry
open NRR
open NRR.BodySpace
variable {C : ℕ → TopologicalSpace.NonemptyCompacts Plane}
variable {C₀ : TopologicalSpace.NonemptyCompacts Plane}

theorem NRR.BodySpace.exists_tendsto_points_of_tendsto_nonemptyCompacts
    (hC : Tendsto C atTop (𝓝 C₀))
    {x : Plane} (hx : x ∈ (C₀ : Set Plane)) :
    ∃ xseq : ℕ → Plane,
      (∀ m, xseq m ∈ (C m : Set Plane)) ∧
      Tendsto xseq atTop (𝓝 x) := by sorry
