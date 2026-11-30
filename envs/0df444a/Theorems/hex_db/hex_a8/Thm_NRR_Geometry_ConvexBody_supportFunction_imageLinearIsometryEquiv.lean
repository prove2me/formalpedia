-- Prove2me | Theorems.hex_db.hex_a8.Thm_NRR_Geometry_ConvexBody_supportFunction_imageLinearIsometryEquiv
-- name    : NRR.Geometry.ConvexBody.supportFunction_imageLinearIsometryEquiv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:08:34.541214+00:00
-- url     : https://prove2.me/theorems/dba881c3-841a-5ee5-94d4-6b8e16240047
-- title:
--   Convex Body: support Function image Linear Isometry Equiv
-- statement:
--   **Image under a linear isometry equivalence.** `h_{eK}(u) = h_K(e⁻¹ u)`.
--
--   Unlike a general linear equivalence, an isometry pulls the direction back through `e.symm`,
--   because the adjoint of a linear isometry equivalence is its inverse. No completeness hypothesis
--   is required.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/SupportFunctionTransform.lean#L149-L172
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/SupportFunctionTransform.lean#L149-L172

import Definitions.hex_07.hex_e9.Def_NRR_Geometry_ConvexBody_SupportFunctionBasic
import Definitions.hex_24.hex_82.Def_NRR_Geometry_ConvexBody_SupportFunctionTransform
set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem NRR.Geometry.ConvexBody.supportFunction_imageLinearIsometryEquiv
    (K : ConvexBody E) (e : E ≃ₗᵢ[ℝ] F) (u : F) :
    supportFunction (K.imageLinearIsometryEquiv e) u =
      supportFunction K (e.symm u) := by sorry
