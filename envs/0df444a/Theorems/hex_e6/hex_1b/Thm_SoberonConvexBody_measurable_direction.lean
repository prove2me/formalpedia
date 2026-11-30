-- Prove2me | Theorems.hex_e6.hex_1b.Thm_SoberonConvexBody_measurable_direction
-- name    : SoberonConvexBody.measurable_direction
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:08:11.224758+00:00
-- url     : https://prove2.me/theorems/e61b6075-2128-5913-9d2d-cabce6b3dd13
-- title:
--   Soberon Convex Body: measurable direction
-- statement:
--   `direction` is Borel measurable.  It is discontinuous only at the origin,
--   but measurability is all that is needed for the radial sets.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/WulffVolume.lean#L40-L42
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/WulffVolume.lean#L40-L42

import Mathlib
import Definitions.hex_4b.hex_eb.Def_SoberonConvexBody_WulffComparison
import Definitions.hex_f2.hex_a7.Def_SoberonConvexBody_Stability
import Definitions.hex_5b.hex_e6.Def_SoberonConvexBody_WulffVolume
import Theorems.hex_0e.hex_41.Thm_SoberonConvexBody_ShellBounds_measurable_direction

set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory
open scoped Pointwise

theorem SoberonConvexBody.measurable_direction : Measurable (direction : E4 → E4) := by sorry
