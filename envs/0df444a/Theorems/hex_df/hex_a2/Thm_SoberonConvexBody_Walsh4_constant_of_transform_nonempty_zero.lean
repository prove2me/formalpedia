-- Prove2me | Theorems.hex_df.hex_a2.Thm_SoberonConvexBody_Walsh4_constant_of_transform_nonempty_zero
-- name    : SoberonConvexBody.Walsh4.constant_of_transform_nonempty_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:54:34.889666+00:00
-- url     : https://prove2.me/theorems/dfa21ae3-9b3b-5185-9f7b-659a9a8dd63c
-- title:
--   Walsh4: constant of transform nonempty zero
-- statement:
--   The trivial coefficient together with the 15 zero non-trivial coefficients
--   forces all 16 values to be equal.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/Walsh4.lean#L121-L141
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/Walsh4.lean#L121-L141

import Mathlib
import Definitions.hex_e6.hex_51.Def_SoberonConvexBody_Walsh4
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open SoberonConvexBody.Walsh4
open scoped BigOperators
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem SoberonConvexBody.Walsh4.constant_of_transform_nonempty_zero
    (m : Pattern → ℝ) (total : ℝ)
    (h0 : transform m ∅ = total)
    (h : ∀ I : Index, I.Nonempty → transform m I = 0) :
    ∀ s : Pattern, m s = total / 16 := by sorry
