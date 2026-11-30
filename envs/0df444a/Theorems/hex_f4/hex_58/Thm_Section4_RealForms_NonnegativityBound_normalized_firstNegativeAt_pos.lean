-- Prove2me | Theorems.hex_f4.hex_58.Thm_Section4_RealForms_NonnegativityBound_normalized_firstNegativeAt_pos
-- name    : Section4.RealForms.NonnegativityBound.normalized_firstNegativeAt_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:35:15.301875+00:00
-- url     : https://prove2.me/theorems/f458d15c-1152-451a-a762-2a2c3bc611f2
-- title:
--   Nonnegativity Bound: normalized first Negative At pos
-- statement:
--   A normalized form cannot have its first negative coefficient at index zero.
--
--   Source: https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/NonnegativityBound.lean#L265-L273
-- source:
--   https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/NonnegativityBound.lean#L265-L273

import Definitions.hex_f4.hex_a0.Def_Section4_FiniteDetermination
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Definitions.hex_66.hex_03.Def_Section4_NonnegativityBound
set_option autoImplicit false
open Set
open scoped MatrixGroups UpperHalfPlane
open Section4 Section4.RealForms
open UpperHalfPlane
open Section4.RealForms.NonnegativityBound

theorem Section4.RealForms.NonnegativityBound.normalized_firstNegativeAt_pos {k : ℤ} {f : NormalizedRealModularForm k} {n : ℕ}
    (hn : NormalizedFirstNegativeAt f n) : 0 < n := by sorry
