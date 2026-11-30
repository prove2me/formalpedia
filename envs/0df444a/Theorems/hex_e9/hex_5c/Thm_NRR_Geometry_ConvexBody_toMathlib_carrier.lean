-- Prove2me | Theorems.hex_e9.hex_5c.Thm_NRR_Geometry_ConvexBody_toMathlib_carrier
-- name    : NRR.Geometry.ConvexBody.toMathlib_carrier
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:55:39.288181+00:00
-- url     : https://prove2.me/theorems/e95cfff7-857b-53e5-ad78-c3dbb136d89c
-- title:
--   Convex Body: to Mathlib carrier
-- statement:
--   The Convex Body construction uses the to Mathlib carrier property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/ConvexBody.lean#L56-L60
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/ConvexBody.lean#L56-L60

import Definitions.hex_a9.hex_c7.Def_NRR_Geometry_ConvexBody_Interior
import Definitions.hex_f6.hex_1c.Def_NRR_Geometry_ConvexBody_PlanarCircle
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
set_option autoImplicit true
open MeasureTheory
open NRR NRR.Geometry NRR.Geometry.ConvexBody

theorem NRR.Geometry.ConvexBody.toMathlib_carrier
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : NRR.Geometry.ConvexBody E) :
    ((K.toMathlib : _root_.ConvexBody E) : Set E) = (K : Set E) := by sorry

attribute [defeq] NRR.Geometry.ConvexBody.toMathlib_carrier
