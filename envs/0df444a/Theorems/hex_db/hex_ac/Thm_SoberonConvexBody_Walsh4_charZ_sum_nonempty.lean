-- Prove2me | Theorems.hex_db.hex_ac.Thm_SoberonConvexBody_Walsh4_charZ_sum_nonempty
-- name    : SoberonConvexBody.Walsh4.charZ_sum_nonempty
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:54:15.137269+00:00
-- url     : https://prove2.me/theorems/dbac1dba-a066-5d2b-a0da-577758c6ba9a
-- title:
--   Walsh4: char Z sum nonempty
-- statement:
--   A closed finite identity: every non-trivial character sums to zero.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/Walsh4.lean#L50-L52
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/Walsh4.lean#L50-L52

import Mathlib
import Definitions.hex_e6.hex_51.Def_SoberonConvexBody_Walsh4
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open SoberonConvexBody.Walsh4
open scoped BigOperators
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem SoberonConvexBody.Walsh4.charZ_sum_nonempty :
    ∀ I : Index, I.Nonempty → (∑ s : Pattern, charZ I s) = 0 := by sorry
