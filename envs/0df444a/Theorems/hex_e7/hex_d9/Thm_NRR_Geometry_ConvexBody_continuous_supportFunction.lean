-- Prove2me | Theorems.hex_e7.hex_d9.Thm_NRR_Geometry_ConvexBody_continuous_supportFunction
-- name    : NRR.Geometry.ConvexBody.continuous_supportFunction
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:51:12.81106+00:00
-- url     : https://prove2.me/theorems/e7d99956-94cf-42e3-8736-a327e6121da2
-- title:
--   Convex Body: continuous support Function
-- statement:
--   **Full-space continuity** of the support function in the direction variable.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/SupportFunctionContinuity.lean#L88-L92
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/SupportFunctionContinuity.lean#L88-L92

import Definitions.hex_07.hex_e9.Def_NRR_Geometry_ConvexBody_SupportFunctionBasic
import Definitions.hex_4b.hex_91.Def_NRR_Geometry_ConvexBody_SupportFunctionContinuity
set_option autoImplicit true
set_option linter.unusedVariables false
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem NRR.Geometry.ConvexBody.continuous_supportFunction
    (K : ConvexBody E) :
    Continuous (fun u : E => supportFunction K u) := by sorry
