-- Prove2me | Theorems.hex_f4.hex_29.Thm_Section4_RealForms_FiniteDetermination_isBounded_nonnegativeCoordinates
-- name    : Section4.RealForms.FiniteDetermination.isBounded_nonnegativeCoordinates
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:53:43.400115+00:00
-- url     : https://prove2.me/theorems/f4293f5c-d417-551b-bdea-4f59dfaad587
-- title:
--   Finite Determination: is Bounded nonnegative Coordinates
-- statement:
--   The sign-change theorem blocks every nonzero cusp direction, so the full
--   nonnegative-coordinate set is bounded.
--
--   Source: https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/FiniteDetermination.lean#L180-L186
-- source:
--   https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/FiniteDetermination.lean#L180-L186

import Definitions.hex_86.hex_3e.Def_Section4_EisensteinDomination
import Definitions.hex_20.hex_c3.Def_Section4_RealCuspSignChange
import Definitions.hex_f4.hex_a0.Def_Section4_FiniteDetermination
set_option autoImplicit false
open Metric Set
open scoped MatrixGroups UpperHalfPlane Topology
open Section4 Section4.RealForms
open Section4.RealForms.FiniteDetermination

theorem Section4.RealForms.FiniteDetermination.isBounded_nonnegativeCoordinates (k : ℕ) (hkpos : 0 < k)
    (hk4 : k % 4 = 0) :
    Bornology.IsBounded (nonnegativeCoordinates k hkpos hk4) := by sorry
