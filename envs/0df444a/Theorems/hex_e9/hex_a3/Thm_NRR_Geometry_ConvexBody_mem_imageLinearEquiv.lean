-- Prove2me | Theorems.hex_e9.hex_a3.Thm_NRR_Geometry_ConvexBody_mem_imageLinearEquiv
-- name    : NRR.Geometry.ConvexBody.mem_imageLinearEquiv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:47:51.632926+00:00
-- url     : https://prove2.me/theorems/e9a3a624-bd19-5452-9a9a-956efe31a792
-- title:
--   Convex Body: mem image Linear Equiv
-- statement:
--   The Convex Body construction uses the mem image Linear Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/LinearImage.lean#L76-L83
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/LinearImage.lean#L76-L83

import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
import Definitions.hex_78.hex_ea.Def_NRR_Geometry_ConvexBody_LinearImage
set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem NRR.Geometry.ConvexBody.mem_imageLinearEquiv (K : ConvexBody E) (e : E ≃L[ℝ] F) (y : F) :
    y ∈ (K.imageLinearEquiv e : Set F) ↔ e.symm y ∈ (K : Set E) := by sorry
