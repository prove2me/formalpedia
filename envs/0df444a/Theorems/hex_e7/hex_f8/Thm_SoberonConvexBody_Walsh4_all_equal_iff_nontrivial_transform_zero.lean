-- Prove2me | Theorems.hex_e7.hex_f8.Thm_SoberonConvexBody_Walsh4_all_equal_iff_nontrivial_transform_zero
-- name    : SoberonConvexBody.Walsh4.all_equal_iff_nontrivial_transform_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:54:41.008139+00:00
-- url     : https://prove2.me/theorems/e7f8ab06-b2a6-54bd-bd8c-93bce26c7693
-- title:
--   Walsh4: all equal iff nontrivial transform zero
-- statement:
--   Exact equivalence, assuming `total` is the sum of the 16 values.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/Walsh4.lean#L144-L155
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/Walsh4.lean#L144-L155

import Mathlib
import Definitions.hex_e6.hex_51.Def_SoberonConvexBody_Walsh4
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open SoberonConvexBody.Walsh4
open scoped BigOperators
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem SoberonConvexBody.Walsh4.all_equal_iff_nontrivial_transform_zero
    (m : Pattern → ℝ) (total : ℝ)
    (htotal : (∑ s : Pattern, m s) = total) :
    (∀ s : Pattern, m s = total / 16) ↔
      (∀ I : Index, I.Nonempty → transform m I = 0) := by sorry
