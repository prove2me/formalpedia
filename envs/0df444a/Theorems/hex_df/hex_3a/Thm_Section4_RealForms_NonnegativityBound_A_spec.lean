-- Prove2me | Theorems.hex_df.hex_3a.Thm_Section4_RealForms_NonnegativityBound_A_spec
-- name    : Section4.RealForms.NonnegativityBound.A_spec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:28:13.592567+00:00
-- url     : https://prove2.me/theorems/df3a8c28-fcf0-4138-8c5e-40844eabcba6
-- title:
--   Nonnegativity Bound: A spec
-- statement:
--   The Nonnegativity Bound construction uses the A spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/NonnegativityBound.lean#L192-L196
-- source:
--   https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/NonnegativityBound.lean#L192-L196

import Definitions.hex_f4.hex_a0.Def_Section4_FiniteDetermination
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Definitions.hex_66.hex_03.Def_Section4_NonnegativityBound
set_option autoImplicit false
open Set
open scoped MatrixGroups UpperHalfPlane
open Section4 Section4.RealForms
open UpperHalfPlane
open Section4.RealForms.NonnegativityBound

theorem Section4.RealForms.NonnegativityBound.A_spec (k : ℕ) (hkpos : 0 < k) (hk4 : k % 4 = 0) :
    0 < A k ∧ IsNonnegativityBound k (A k) := by sorry
