-- Prove2me | Theorems.hex_ed.hex_6d.Thm_NRR_ConvexSubbody_supportFunctionContinuousFamily
-- name    : NRR.ConvexSubbody.supportFunctionContinuousFamily
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:46:44.30402+00:00
-- url     : https://prove2.me/theorems/ed6ddc74-3341-5216-9bf6-d56a7e3b4269
-- title:
--   Convex Subbody: support Function Continuous Family
-- statement:
--   **Support-function continuous family** for `ConvexSubbody K`: the joint map `(C, u) ↦ h_C(u)`
--   is continuous. (Since the project support function is solid-only, this is the subbody-level analogue
--   of `Geometry.ConvexBody.SupportFunctionContinuousFamily` for the carrier support function.)
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/SupportWidthContinuity.lean#L281-L283
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/SupportWidthContinuity.lean#L281-L283

import Mathlib
import Definitions.hex_f9.hex_8f.Def_NRR_BodySpace_PositiveArea
import Definitions.hex_5a.hex_30.Def_NRR_Geometry_ConvexBody_SupportFunctionParametric
import Definitions.hex_d8.hex_4e.Def_NRR_Geometry_ConvexBody_WidthFamilies
import Definitions.hex_83.hex_7c.Def_NRR_BodySpace_SupportWidthContinuity
set_option autoImplicit true
open MeasureTheory Metric Filter Topology
open NRR.Geometry
open NRR
open NRR.ConvexSubbody
variable {K : Geometry.ConvexBody Plane}

theorem NRR.ConvexSubbody.supportFunctionContinuousFamily :
    Continuous fun z : ConvexSubbody K × Plane => z.1.supportFunction z.2 := by sorry
