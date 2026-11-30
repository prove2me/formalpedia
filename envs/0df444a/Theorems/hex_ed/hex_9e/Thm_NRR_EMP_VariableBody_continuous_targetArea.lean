-- Prove2me | Theorems.hex_ed.hex_9e.Thm_NRR_EMP_VariableBody_continuous_targetArea
-- name    : NRR.EMP.VariableBody.continuous_targetArea
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:32:15.606492+00:00
-- url     : https://prove2.me/theorems/ed9ea3cf-b3bd-57f3-b5bb-300866162c77
-- title:
--   Variable Body: continuous target Area
-- statement:
--   **Continuity of the target area.** The average cell area depends continuously on the parent
--   subbody through the continuity of the area functional.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/AreaVector.lean#L57-L60
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/AreaVector.lean#L57-L60

import Mathlib
import Definitions.hex_23.hex_4e.Def_NRR_EMP_VariableBody_Basic
import Definitions.hex_c8.hex_94.Def_NRR_EMP_VariableBody_CellAreaContinuity
import Definitions.hex_fb.hex_f3.Def_NRR_EMP_VariableBody_AreaVector
set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open NRR NRR.EMP NRR.EMP.VariableBody
variable {K : Geometry.ConvexBody Plane} {A : ℝ} {n : ℕ}

theorem NRR.EMP.VariableBody.continuous_targetArea :
    Continuous fun C : BodySpace K A => targetArea C n := by sorry
