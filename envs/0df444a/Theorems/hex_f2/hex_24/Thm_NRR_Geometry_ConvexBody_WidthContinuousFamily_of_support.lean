-- Prove2me | Theorems.hex_f2.hex_24.Thm_NRR_Geometry_ConvexBody_WidthContinuousFamily_of_support
-- name    : NRR.Geometry.ConvexBody.WidthContinuousFamily.of_support
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:03:16.94105+00:00
-- url     : https://prove2.me/theorems/f2247951-2a26-50b6-a0d7-fbae1d4664ad
-- title:
--   Width Continuous Family: of support
-- statement:
--   **From a support-function continuous family.** If `(t, u) ↦ h_{K_t}(u)` is jointly continuous,
--   then so is `(t, u) ↦ w_{K_t}(u) = h_{K_t}(u) + h_{K_t}(-u)`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/WidthFamilies.lean#L74-L81
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/WidthFamilies.lean#L74-L81

import Definitions.hex_76.hex_ca.Def_NRR_Geometry_ConvexBody_WidthContinuity
import Definitions.hex_a2.hex_6f.Def_NRR_Geometry_ConvexBody_WidthIdentities
import Definitions.hex_5a.hex_30.Def_NRR_Geometry_ConvexBody_SupportFunctionParametric
import Definitions.hex_d8.hex_4e.Def_NRR_Geometry_ConvexBody_WidthFamilies
set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {α : Type*} [TopologicalSpace α]

theorem NRR.Geometry.ConvexBody.WidthContinuousFamily.of_support
    {K : α → ConvexBody E} (hK : SupportFunctionContinuousFamily K) :
    WidthContinuousFamily K := by sorry
