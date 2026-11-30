-- Prove2me | Theorems.hex_e1.hex_ca.Thm_NRR_EMP_VariableBody_abs_weight_sub_le
-- name    : NRR.EMP.VariableBody.abs_weight_sub_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:33:09.460777+00:00
-- url     : https://prove2.me/theorems/e1cafecd-75b5-5d3b-b9a2-9dfa3b913745
-- title:
--   Variable Body: abs weight sub le
-- statement:
--   **Absolute pairwise weight bound.** For any equal-area weight, `|w i - w j|` is bounded by the
--   explicit uniform `weightBound K sites`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/WeightBounds.lean#L97-L107
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/WeightBounds.lean#L97-L107

import Mathlib
import Definitions.hex_23.hex_4e.Def_NRR_EMP_VariableBody_Basic
import Definitions.hex_92.hex_ef.Def_NRR_EMP_VariableBody_CompactSiteFamily
import Definitions.hex_a3.hex_59.Def_NRR_EMP_PowerCellPositiveArea
import Definitions.hex_15.hex_8a.Def_NRR_EMP_VariableBody_WeightBounds
set_option autoImplicit true
open NRR NRR.Geometry NRR.PowerDiagram
open NRR NRR.EMP NRR.EMP.VariableBody
variable {X : Type*} [MetricSpace X] [CompactSpace X] {n : ℕ}
variable {K : Geometry.ConvexBody Plane} {A : ℝ}

theorem NRR.EMP.VariableBody.abs_weight_sub_le
    (sites : SiteFamily X n)
    (hA : 0 < A) (hn : 0 < n)
    {C : BodySpace K A} {x : X} {w : Fin n → ℝ}
    (hw : IsEqualAreaWeight hA C (sites x) w)
    (i j : Fin n) :
    |w i - w j| ≤ weightBound K sites := by sorry
