-- Prove2me | Theorems.hex_f8.hex_8d.Thm_Section4_RealForms_EisensteinDecomposition_coordinates_to_cuspPart
-- name    : Section4.RealForms.EisensteinDecomposition.coordinates_to_cuspPart
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:49:56.764845+00:00
-- url     : https://prove2.me/theorems/f88d1139-f46e-45cd-9020-570fce25becf
-- title:
--   Eisenstein Decomposition: coordinates to cusp Part
-- statement:
--   The Eisenstein Decomposition construction uses the coordinates to cusp Part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/EisensteinDecomposition.lean#L145-L149
-- source:
--   https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/EisensteinDecomposition.lean#L145-L149

import Definitions.hex_c1.hex_c8.Def_Section4_RealForms
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import Definitions.hex_44.hex_f5.Def_Section4_EisensteinDecomposition
set_option autoImplicit false
open scoped MatrixGroups UpperHalfPlane
open Section4 Section4.RealForms
open UpperHalfPlane
open Section4.RealForms.EisensteinDecomposition

theorem Section4.RealForms.EisensteinDecomposition.coordinates_to_cuspPart (k : ℕ) (hkpos : 0 < k)
    (hk4 : k % 4 = 0) (f : NormalizedRealModularForm (k : ℤ)) :
    RealCuspForm.Coordinates.toForm (k : ℤ) (cuspCoordinates k hkpos hk4 f) =
      cuspPart k hkpos hk4 f := by sorry
