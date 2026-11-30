-- Prove2me | Theorems.hex_f8.hex_3a.Thm_NRR_EMP_VariableBody_norm_cell_indicator_le_parent
-- name    : NRR.EMP.VariableBody.norm_cell_indicator_le_parent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:32:13.285827+00:00
-- url     : https://prove2.me/theorems/f83ad9d6-01f0-573b-9f63-24bcdb4d938d
-- title:
--   Variable Body: norm cell indicator le parent
-- statement:
--   The constant parent indicator dominates every cell indicator pointwise.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/CellAreaContinuity.lean#L54-L64
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/CellAreaContinuity.lean#L54-L64

import Mathlib
import Definitions.hex_23.hex_4e.Def_NRR_EMP_VariableBody_Basic
import Definitions.hex_30.hex_7e.Def_NRR_EMP_VariableBody_IndicatorStability
import Definitions.hex_c8.hex_94.Def_NRR_EMP_VariableBody_CellAreaContinuity
set_option autoImplicit true
open MeasureTheory Filter Topology
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open scoped RealInnerProductSpace
open NRR NRR.EMP NRR.EMP.VariableBody
variable {K : Geometry.ConvexBody Plane} {A : ℝ} {n : ℕ}

theorem NRR.EMP.VariableBody.norm_cell_indicator_le_parent
    (hA : 0 < A) (C : BodySpace K A)
    (s : Config n) (w : Fin n → ℝ) (i : Fin n) (x : Plane) :
    ‖(cellSet hA C s w i).indicator (fun _ => (1 : ℝ)) x‖
      ≤ (K : Set Plane).indicator (fun _ => (1 : ℝ)) x := by sorry
