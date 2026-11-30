-- Prove2me | Theorems.hex_fa.hex_dd.Thm_Section4_RealForms_EisensteinDomination_basisCoeff_isBigO
-- name    : Section4.RealForms.EisensteinDomination.basisCoeff_isBigO
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:50:51.031411+00:00
-- url     : https://prove2.me/theorems/faddf739-655d-5872-98be-0d2715677df5
-- title:
--   Eisenstein Domination: basis Coeff is Big O
-- statement:
--   The Eisenstein Domination construction uses the basis Coeff is Big O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/EisensteinDomination.lean#L61-L67
-- source:
--   https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/EisensteinDomination.lean#L61-L67

import Definitions.hex_2a.hex_10.Def_Section4_EisensteinPositivity
import Definitions.hex_8a.hex_7c.Def_Section4_FiniteHalfspace
import Mathlib.NumberTheory.ModularForms.Bounds
import Definitions.hex_86.hex_3e.Def_Section4_EisensteinDomination
set_option autoImplicit false
open Filter Metric Set Asymptotics
open scoped MatrixGroups UpperHalfPlane Topology
open Section4 Section4.RealForms
open UpperHalfPlane
open Section4.RealForms.EisensteinDomination

theorem Section4.RealForms.EisensteinDomination.basisCoeff_isBigO (k : ℕ)
    (i : Fin (RealCuspForm.Coordinates.dimension (k : ℤ))) :
    basisCoeff k i =O[atTop] cuspGrowth k := by sorry
