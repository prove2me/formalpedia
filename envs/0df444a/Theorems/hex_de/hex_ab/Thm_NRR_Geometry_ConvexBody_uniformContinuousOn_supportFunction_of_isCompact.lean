-- Prove2me | Theorems.hex_de.hex_ab.Thm_NRR_Geometry_ConvexBody_uniformContinuousOn_supportFunction_of_isCompact
-- name    : NRR.Geometry.ConvexBody.uniformContinuousOn_supportFunction_of_isCompact
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:06:57.740022+00:00
-- url     : https://prove2.me/theorems/deab556c-6ae9-5bba-999f-5aff216e0f7f
-- title:
--   Convex Body: uniform Continuous On support Function of is Compact
-- statement:
--   **Uniform continuity on a subset.** The global Lipschitz bound gives uniform continuity on
--   any set (in particular any compact set). The compactness hypothesis `_hs` is kept to match the
--   requested API but is in fact unnecessary: uniform continuity holds on every subset.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/SupportFunctionContinuity.lean#L109-L113
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/SupportFunctionContinuity.lean#L109-L113

import Definitions.hex_07.hex_e9.Def_NRR_Geometry_ConvexBody_SupportFunctionBasic
import Definitions.hex_4b.hex_91.Def_NRR_Geometry_ConvexBody_SupportFunctionContinuity
set_option autoImplicit true
set_option linter.unusedVariables false
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem NRR.Geometry.ConvexBody.uniformContinuousOn_supportFunction_of_isCompact
    (K : ConvexBody E) {s : Set E} (hs : IsCompact s) :
    UniformContinuousOn (fun u : E => supportFunction K u) s := by sorry
