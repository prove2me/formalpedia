-- Prove2me | Theorems.hex_f4.hex_8f.Thm_Section4_RealForms_FiniteDetermination_exists_finite_coefficient_test_levelOne
-- name    : Section4.RealForms.FiniteDetermination.exists_finite_coefficient_test_levelOne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:57:14.606653+00:00
-- url     : https://prove2.me/theorems/f48ff0b7-008e-460d-b5e8-16967ec7726a
-- title:
--   Finite Determination: exists finite coefficient test level One
-- statement:
--   The finite-set coefficient test corresponding directly to Theorem 5 of the paper.  All
--   indices in the witness are positive; the normalized constant coefficient is not included.
--
--   Source: https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/FiniteDetermination.lean#L241-L260
-- source:
--   https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/FiniteDetermination.lean#L241-L260

import Definitions.hex_86.hex_3e.Def_Section4_EisensteinDomination
import Definitions.hex_20.hex_c3.Def_Section4_RealCuspSignChange
import Definitions.hex_f4.hex_a0.Def_Section4_FiniteDetermination
set_option autoImplicit false
open Metric Set
open scoped MatrixGroups UpperHalfPlane Topology
open Section4 Section4.RealForms
open Section4.RealForms.FiniteDetermination

theorem Section4.RealForms.FiniteDetermination.exists_finite_coefficient_test_levelOne (k : ℕ) (hkpos : 0 < k)
    (hk4 : k % 4 = 0) :
    ∃ A : Finset ℕ,
      (∀ n ∈ A, 0 < n) ∧
      ∀ f : NormalizedRealModularForm (k : ℤ),
        ((∀ n ∈ A, 0 ≤ NormalizedRealModularForm.coeff f n) ↔
          ∀ n, 0 ≤ NormalizedRealModularForm.coeff f n) := by sorry
