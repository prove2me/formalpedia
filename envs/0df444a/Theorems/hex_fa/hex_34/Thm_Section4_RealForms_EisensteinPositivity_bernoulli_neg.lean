-- Prove2me | Theorems.hex_fa.hex_34.Thm_Section4_RealForms_EisensteinPositivity_bernoulli_neg
-- name    : Section4.RealForms.EisensteinPositivity.bernoulli_neg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:50:29.506187+00:00
-- url     : https://prove2.me/theorems/fa349447-a6a3-5baf-b262-cceeca806bbd
-- title:
--   Eisenstein Positivity: bernoulli neg
-- statement:
--   The Bernoulli number in a positive weight divisible by four is negative.
--
--   Source: https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/EisensteinPositivity.lean#L22-L47
-- source:
--   https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/EisensteinPositivity.lean#L22-L47

import Definitions.hex_44.hex_f5.Def_Section4_EisensteinDecomposition
import Mathlib.NumberTheory.ZetaValues
import Definitions.hex_2a.hex_10.Def_Section4_EisensteinPositivity
set_option autoImplicit false
open scoped MatrixGroups UpperHalfPlane
open Section4 Section4.RealForms
open UpperHalfPlane
open Section4.RealForms.EisensteinPositivity

theorem Section4.RealForms.EisensteinPositivity.bernoulli_neg (k : ℕ) (hkpos : 0 < k) (hk4 : k % 4 = 0) : bernoulli k < 0 := by sorry
