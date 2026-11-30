-- Prove2me | Theorems.hex_e2.hex_62.Thm_NRR_Geometry_ConvexBody_supportFunction_lipschitzWith
-- name    : NRR.Geometry.ConvexBody.supportFunction_lipschitzWith
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:53:20.331893+00:00
-- url     : https://prove2.me/theorems/e262d576-5616-5993-babe-5a2a739572ed
-- title:
--   Convex Body: support Function lipschitz With
-- statement:
--   **Bundled Lipschitz.** The support function is `R.toNNReal`-Lipschitz when `K ⊆ closedBall 0 R`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/SupportFunctionContinuity.lean#L78-L85
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/SupportFunctionContinuity.lean#L78-L85

import Definitions.hex_07.hex_e9.Def_NRR_Geometry_ConvexBody_SupportFunctionBasic
import Definitions.hex_4b.hex_91.Def_NRR_Geometry_ConvexBody_SupportFunctionContinuity
set_option autoImplicit true
set_option linter.unusedVariables false
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem NRR.Geometry.ConvexBody.supportFunction_lipschitzWith
    (K : ConvexBody E) {R : ℝ} (hRnn : 0 ≤ R)
    (hR : ∀ x ∈ (K : Set E), ‖x‖ ≤ R) :
    LipschitzWith R.toNNReal (fun u : E => supportFunction K u) := by sorry
