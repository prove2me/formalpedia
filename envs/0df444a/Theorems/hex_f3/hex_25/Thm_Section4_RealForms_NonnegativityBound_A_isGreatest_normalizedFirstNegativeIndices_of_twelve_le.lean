-- Prove2me | Theorems.hex_f3.hex_25.Thm_Section4_RealForms_NonnegativityBound_A_isGreatest_normalizedFirstNegativeIndices_of_twelve_le
-- name    : Section4.RealForms.NonnegativityBound.A_isGreatest_normalizedFirstNegativeIndices_of_twelve_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:43:33.249966+00:00
-- url     : https://prove2.me/theorems/f325b692-ae75-41d7-aed1-176649701965
-- title:
--   Nonnegativity Bound: A is Greatest normalized First Negative Indices of twelve le
-- statement:
--   Unconditional maximum characterization in the nontrivial admissible range `12 ≤ k`.
--
--   Source: https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/NonnegativityBound.lean#L403-L407
-- source:
--   https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/NonnegativityBound.lean#L403-L407

import Definitions.hex_f4.hex_a0.Def_Section4_FiniteDetermination
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Definitions.hex_66.hex_03.Def_Section4_NonnegativityBound
set_option autoImplicit false
open Set
open scoped MatrixGroups UpperHalfPlane
open Section4 Section4.RealForms
open UpperHalfPlane
open Section4.RealForms.NonnegativityBound

theorem Section4.RealForms.NonnegativityBound.A_isGreatest_normalizedFirstNegativeIndices_of_twelve_le (k : ℕ)
    (hkpos : 0 < k) (hk4 : k % 4 = 0) (hk12 : 12 ≤ k) :
    IsGreatest (normalizedFirstNegativeIndices k) (A k) := by sorry
