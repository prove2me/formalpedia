-- Prove2me | Theorems.hex_ef.hex_46.Thm_SoberonConvexBody_ShellBounds_volumeIoiPow_radialBand
-- name    : SoberonConvexBody.ShellBounds.volumeIoiPow_radialBand
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:46:28.331181+00:00
-- url     : https://prove2.me/theorems/ef460f24-0b76-5e9f-9072-6ef97065616c
-- title:
--   Shell Bounds: volume Ioi Pow radial Band
-- statement:
--   The Shell Bounds construction uses the volume Ioi Pow radial Band property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/ShellBounds.lean#L81-L101
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/ShellBounds.lean#L81-L101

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

theorem SoberonConvexBody.ShellBounds.volumeIoiPow_radialBand (a b : Real) (ha : 0 ≤ a) (hab : a ≤ b) :
    Measure.volumeIoiPow 3 (radialBand a b) = ENNReal.ofReal ((b-a)/4) := by sorry
