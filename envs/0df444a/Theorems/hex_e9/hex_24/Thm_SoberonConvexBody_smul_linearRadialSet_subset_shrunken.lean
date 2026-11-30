-- Prove2me | Theorems.hex_e9.hex_24.Thm_SoberonConvexBody_smul_linearRadialSet_subset_shrunken
-- name    : SoberonConvexBody.smul_linearRadialSet_subset_shrunken
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:09:35.180454+00:00
-- url     : https://prove2.me/theorems/e9242bf7-c8d1-44f0-8b48-5a200b7d8d2c
-- title:
--   Soberon Convex Body: smul linear Radial Set subset shrunken
-- statement:
--   A global homothety of factor `1 - 2 D eps^2` fits inside the radially
--   shrunken model.  This is the step that replaces a variable-radius polar volume
--   calculation.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/WulffVolume.lean#L121-L165
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/WulffVolume.lean#L121-L165

import Mathlib
import Definitions.hex_4b.hex_eb.Def_SoberonConvexBody_WulffComparison
import Definitions.hex_f2.hex_a7.Def_SoberonConvexBody_Stability
import Definitions.hex_5b.hex_e6.Def_SoberonConvexBody_WulffVolume
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory
open scoped Pointwise

theorem SoberonConvexBody.smul_linearRadialSet_subset_shrunken
    {tau eps M D : ℝ} (_hM : 0 ≤ M) (hD : 0 ≤ D)
    (hbound : ∀ u : E4, ‖u‖ = 1 → |angularPerturbation tau u| ≤ M)
    (heM : |eps| * M ≤ 2)
    (hdelta : 2 * D * eps^2 < 1) :
    (1 - 2 * D * eps^2) • linearRadialSet tau eps ⊆
      shrunkenLinearRadialSet tau eps D := by sorry
