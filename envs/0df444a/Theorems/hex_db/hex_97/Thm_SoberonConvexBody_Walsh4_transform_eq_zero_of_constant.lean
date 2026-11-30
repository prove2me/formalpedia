-- Prove2me | Theorems.hex_db.hex_97.Thm_SoberonConvexBody_Walsh4_transform_eq_zero_of_constant
-- name    : SoberonConvexBody.Walsh4.transform_eq_zero_of_constant
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:54:48.365118+00:00
-- url     : https://prove2.me/theorems/db974361-f203-42a7-b148-35cb3f8f5aa6
-- title:
--   Walsh4: transform eq zero of constant
-- statement:
--   Constant cell masses imply vanishing of every nonempty Walsh coefficient.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/Walsh4.lean#L106-L117
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/Walsh4.lean#L106-L117

import Mathlib
import Definitions.hex_e6.hex_51.Def_SoberonConvexBody_Walsh4
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open SoberonConvexBody.Walsh4
open scoped BigOperators
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem SoberonConvexBody.Walsh4.transform_eq_zero_of_constant
    (m : Pattern → ℝ) (a : ℝ) (hm : ∀ s, m s = a) :
    ∀ I : Index, I.Nonempty → transform m I = 0 := by sorry
