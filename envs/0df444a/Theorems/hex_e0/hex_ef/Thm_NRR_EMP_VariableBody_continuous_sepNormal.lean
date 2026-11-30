-- Prove2me | Theorems.hex_e0.hex_ef.Thm_NRR_EMP_VariableBody_continuous_sepNormal
-- name    : NRR.EMP.VariableBody.continuous_sepNormal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:30:38.371676+00:00
-- url     : https://prove2.me/theorems/e0efb5a3-5478-5bf3-aa36-577ccecc00b8
-- title:
--   Variable Body: continuous sep Normal
-- statement:
--   The separating normal varies continuously with the configuration.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/HalfspaceCoefficients.lean#L44-L51
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/HalfspaceCoefficients.lean#L44-L51

import Definitions.hex_23.hex_4e.Def_NRR_EMP_VariableBody_Basic
import Definitions.hex_72.hex_d0.Def_NRR_PowerDiagram_CellAreaContinuityWeights
import Definitions.hex_18.hex_53.Def_NRR_ConfigurationSpace
import Definitions.hex_53.hex_22.Def_NRR_EMP_VariableBody_HalfspaceCoefficients
set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open scoped RealInnerProductSpace
open NRR NRR.EMP NRR.EMP.VariableBody
variable {K : Geometry.ConvexBody Plane} {A : ℝ} {n : ℕ} (hA : 0 < A)

theorem NRR.EMP.VariableBody.continuous_sepNormal (i j : Fin n) :
    Continuous fun s : Config n => sepNormal s i j := by sorry
