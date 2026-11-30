-- Prove2me | Theorems.hex_e2.hex_47.Thm_NRR_Geometry_ConvexBody_cutAreaLower_nonneg
-- name    : NRR.Geometry.ConvexBody.cutAreaLower_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:21:21.275147+00:00
-- url     : https://prove2.me/theorems/e247869f-1ead-471c-acdd-824a354e6b47
-- title:
--   Convex Body: cut Area Lower nonneg
-- statement:
--   The Convex Body construction uses the cut Area Lower nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/HalfSpaceCutArea.lean#L44-L47
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/HalfSpaceCutArea.lean#L44-L47

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_43.hex_f6.Def_NRR_Geometry_ConvexBody_HalfspaceCut
import Definitions.hex_78.hex_8b.Def_NRR_HalfSpaceCutArea
set_option autoImplicit true
open MeasureTheory
open scoped RealInnerProductSpace
open NRR NRR.Geometry NRR.Geometry.ConvexBody

theorem NRR.Geometry.ConvexBody.cutAreaLower_nonneg
    (K : ConvexBody Plane) (u : Plane) (c : ℝ) :
    0 ≤ cutAreaLower K u c := by sorry
