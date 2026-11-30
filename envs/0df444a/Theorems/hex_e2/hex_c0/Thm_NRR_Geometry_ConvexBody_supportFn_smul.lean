-- Prove2me | Theorems.hex_e2.hex_c0.Thm_NRR_Geometry_ConvexBody_supportFn_smul
-- name    : NRR.Geometry.ConvexBody.supportFn_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:09:05.711401+00:00
-- url     : https://prove2.me/theorems/e2c067eb-b961-5ead-b8a9-e3e95e9f910c
-- title:
--   Convex Body: support Fn smul
-- statement:
--   Positive homogeneity of the support function.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/SupportFunction.lean#L44-L46
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/SupportFunction.lean#L44-L46

import Definitions.hex_5e.hex_c5.Def_NRR_Geometry_ConvexBody_SupportFunction
import Definitions.hex_07.hex_e9.Def_NRR_Geometry_ConvexBody_SupportFunctionBasic
import Definitions.hex_4b.hex_91.Def_NRR_Geometry_ConvexBody_SupportFunctionContinuity
import Definitions.hex_24.hex_82.Def_NRR_Geometry_ConvexBody_SupportFunctionTransform
import Definitions.hex_eb.hex_b5.Def_NRR_Geometry_ConvexBody_Width
import Definitions.hex_76.hex_ca.Def_NRR_Geometry_ConvexBody_WidthContinuity
import Definitions.hex_a2.hex_6f.Def_NRR_Geometry_ConvexBody_WidthIdentities
import Definitions.hex_f6.hex_1c.Def_NRR_Geometry_ConvexBody_PlanarCircle
import Definitions.hex_b3.hex_49.Def_NRR_SupportFunction
set_option autoImplicit true
open scoped RealInnerProductSpace
open NRR NRR.Geometry NRR.Geometry.ConvexBody

theorem NRR.Geometry.ConvexBody.supportFn_smul (K : ConvexBody Plane) {c : ℝ} (hc : 0 ≤ c) (u : Plane) :
    K.supportFn (c • u) = c * K.supportFn u := by sorry
