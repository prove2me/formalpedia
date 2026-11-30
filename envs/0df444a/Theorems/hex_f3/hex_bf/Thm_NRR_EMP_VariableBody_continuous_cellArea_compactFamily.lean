-- Prove2me | Theorems.hex_f3.hex_bf.Thm_NRR_EMP_VariableBody_continuous_cellArea_compactFamily
-- name    : NRR.EMP.VariableBody.continuous_cellArea_compactFamily
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:34:53.119592+00:00
-- url     : https://prove2.me/theorems/f3bf1ab6-8800-52a0-8e2d-35f3b18cc7ea
-- title:
--   Variable Body: continuous cell Area compact Family
-- statement:
--   **Compact-family composition form.** For a continuous site family `sites : C(X, Config n)`,
--   the restricted cell area is continuous jointly in the parent subbody, the base point `x : X`, and
--   the weight vector. Only continuity of `X` is used; compactness is not required.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/CellAreaContinuity.lean#L111-L123
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/CellAreaContinuity.lean#L111-L123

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

theorem NRR.EMP.VariableBody.continuous_cellArea_compactFamily
    {X : Type*} [MetricSpace X]
    (sites : C(X, Config n))
    (hA : 0 < A) (i : Fin n) :
    Continuous fun z :
        BodySpace K A × X × (Fin n → ℝ) =>
      cellArea hA z.1 (sites z.2.1) z.2.2 i := by sorry
