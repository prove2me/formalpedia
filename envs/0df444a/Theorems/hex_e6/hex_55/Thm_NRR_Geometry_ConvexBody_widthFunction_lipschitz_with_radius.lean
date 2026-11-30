-- Prove2me | Theorems.hex_e6.hex_55.Thm_NRR_Geometry_ConvexBody_widthFunction_lipschitz_with_radius
-- name    : NRR.Geometry.ConvexBody.widthFunction_lipschitz_with_radius
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:04:12.394292+00:00
-- url     : https://prove2.me/theorems/e6559e90-06b3-507a-903d-ef6d3bc3f34d
-- title:
--   Convex Body: width Function lipschitz with radius
-- statement:
--   **Lipschitz estimate.** If every point of `K` has norm at most `R`, the width function
--   satisfies `|w_K(u) - w_K(v)| ≤ (2 R) · ‖u - v‖`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/WidthContinuity.lean#L61-L89
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/WidthContinuity.lean#L61-L89

import Definitions.hex_eb.hex_b5.Def_NRR_Geometry_ConvexBody_Width
import Definitions.hex_4b.hex_91.Def_NRR_Geometry_ConvexBody_SupportFunctionContinuity
import Definitions.hex_76.hex_ca.Def_NRR_Geometry_ConvexBody_WidthContinuity
set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem NRR.Geometry.ConvexBody.widthFunction_lipschitz_with_radius
    (K : ConvexBody E) {R : ℝ}
    (hR : ∀ x ∈ (K : Set E), ‖x‖ ≤ R) :
    ∀ u v : E,
      |widthFunction K u - widthFunction K v| ≤ (2 * R) * ‖u - v‖ := by sorry
