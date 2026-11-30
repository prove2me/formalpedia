-- Prove2me | Theorems.hex_f6.hex_b3.Thm_Section4_RealForms_EisensteinDomination_basisAbsSum_isLittleO_eisensteinPower
-- name    : Section4.RealForms.EisensteinDomination.basisAbsSum_isLittleO_eisensteinPower
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:51:20.377406+00:00
-- url     : https://prove2.me/theorems/f6b3165d-120a-598e-b021-1f728dbac967
-- title:
--   Eisenstein Domination: basis Abs Sum is Little O eisenstein Power
-- statement:
--   The single finite envelope of all coordinate-basis coefficients is little-oh of the
--   Eisenstein polynomial power.
--
--   Source: https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/EisensteinDomination.lean#L146-L150
-- source:
--   https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/EisensteinDomination.lean#L146-L150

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

theorem Section4.RealForms.EisensteinDomination.basisAbsSum_isLittleO_eisensteinPower (k : ℕ) (hkpos : 0 < k)
    (hk4 : k % 4 = 0) :
    basisAbsSum k =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (k - 1)) := by sorry
