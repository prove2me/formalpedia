-- Prove2me | Theorems.hex_f0.hex_fb.Thm_SoberonConvexBody_ShellBounds_volume_shellStrips_le
-- name    : SoberonConvexBody.ShellBounds.volume_shellStrips_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:47:42.202126+00:00
-- url     : https://prove2.me/theorems/f0fbf0c1-4adf-5c20-80af-686877b4b842
-- title:
--   Shell Bounds: volume shell Strips le
-- statement:
--   The Shell Bounds construction uses the volume shell Strips le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/ShellBounds.lean#L151-L164
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/ShellBounds.lean#L151-L164

import Definitions.hex_55.hex_39.Def_SoberonConvexBody_GeometryCore
import Definitions.hex_f1.hex_2e.Def_SoberonConvexBody_SphereBounds
import Definitions.hex_a9.hex_ca.Def_SoberonConvexBody_ShellBounds
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory
open scoped BigOperators
open SoberonConvexBody.ShellBounds
open SphereGeometry

theorem SoberonConvexBody.ShellBounds.volume_shellStrips_le (a b : Real) (ha : 0 ≤ a) (hab : a ≤ b)
    (q : Fin 4 -> E4) (hq : Tensors.IsONFrame q)
    (h : Real) (hh : 0 ≤ h) :
    volume (shellStrips a b q h) ≤ ENNReal.ofReal (64 * h * (b-a)) := by sorry
