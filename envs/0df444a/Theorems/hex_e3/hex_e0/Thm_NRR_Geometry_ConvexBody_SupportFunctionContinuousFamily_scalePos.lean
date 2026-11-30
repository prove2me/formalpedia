-- Prove2me | Theorems.hex_e3.hex_e0.Thm_NRR_Geometry_ConvexBody_SupportFunctionContinuousFamily_scalePos
-- name    : NRR.Geometry.ConvexBody.SupportFunctionContinuousFamily.scalePos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:52:37.266417+00:00
-- url     : https://prove2.me/theorems/e3e046a2-2d35-4ebb-9e93-56633b9a3ae8
-- title:
--   Support Function Continuous Family: scale Pos
-- statement:
--   **Positively scaled family.** Scaling a continuous family by a continuous positive function
--   keeps it a support-function continuous family, using `h_{r K}(u) = r · h_K(u)`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/SupportFunctionParametric.lean#L142-L148
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/SupportFunctionParametric.lean#L142-L148

import Definitions.hex_4b.hex_91.Def_NRR_Geometry_ConvexBody_SupportFunctionContinuity
import Definitions.hex_5a.hex_30.Def_NRR_Geometry_ConvexBody_SupportFunctionParametric
set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {α : Type*} [TopologicalSpace α]

theorem NRR.Geometry.ConvexBody.SupportFunctionContinuousFamily.scalePos
    {K : α → ConvexBody E} (hK : SupportFunctionContinuousFamily K)
    (r : α → ℝ) (hr : ∀ t, 0 < r t) (hcont : Continuous r) :
    SupportFunctionContinuousFamily (fun t => (K t).scalePos (r t) (hr t)) := by sorry
