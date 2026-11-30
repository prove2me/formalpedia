-- Prove2me | Theorems.hex_f3.hex_07.Thm_NRR_Geometry_ConvexBody_widthFunction_smul_direction_of_nonneg
-- name    : NRR.Geometry.ConvexBody.widthFunction_smul_direction_of_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:11:39.82795+00:00
-- url     : https://prove2.me/theorems/f307e748-4feb-5517-931b-52c5790248c7
-- title:
--   Convex Body: width Function smul direction of nonneg
-- statement:
--   **Positive homogeneity (nonnegative scalar).** `w_K(c u) = c · w_K(u)` for `0 ≤ c`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/Width.lean#L79-L84
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/Width.lean#L79-L84

import Definitions.hex_5e.hex_c5.Def_NRR_Geometry_ConvexBody_SupportFunction
import Definitions.hex_07.hex_e9.Def_NRR_Geometry_ConvexBody_SupportFunctionBasic
import Definitions.hex_eb.hex_b5.Def_NRR_Geometry_ConvexBody_Width
set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem NRR.Geometry.ConvexBody.widthFunction_smul_direction_of_nonneg
    (K : ConvexBody E) {c : ℝ} (hc : 0 ≤ c) (u : E) :
    widthFunction K (c • u) = c * widthFunction K u := by sorry
