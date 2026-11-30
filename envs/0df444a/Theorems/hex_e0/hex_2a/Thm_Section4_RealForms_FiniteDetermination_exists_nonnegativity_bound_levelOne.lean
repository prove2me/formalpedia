-- Prove2me | Theorems.hex_e0.hex_2a.Thm_Section4_RealForms_FiniteDetermination_exists_nonnegativity_bound_levelOne
-- name    : Section4.RealForms.FiniteDetermination.exists_nonnegativity_bound_levelOne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:53:30.668962+00:00
-- url     : https://prove2.me/theorems/e02a3ace-ef52-468e-af3c-48ee9d88caf6
-- title:
--   Finite Determination: exists nonnegativity bound level One
-- statement:
--   User-facing well-definedness statement: there is a finite nonnegativity bound for normalized
--   real level-one modular forms in every positive weight divisible by four.
--
--   Source: https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/FiniteDetermination.lean#L296-L302
-- source:
--   https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/FiniteDetermination.lean#L296-L302

import Definitions.hex_86.hex_3e.Def_Section4_EisensteinDomination
import Definitions.hex_20.hex_c3.Def_Section4_RealCuspSignChange
import Definitions.hex_f4.hex_a0.Def_Section4_FiniteDetermination
set_option autoImplicit false
open Metric Set
open scoped MatrixGroups UpperHalfPlane Topology
open Section4 Section4.RealForms
open Section4.RealForms.FiniteDetermination

theorem Section4.RealForms.FiniteDetermination.exists_nonnegativity_bound_levelOne (k : ℕ) (hkpos : 0 < k)
    (hk4 : k % 4 = 0) :
    ∃ N : ℕ, ∀ f : NormalizedRealModularForm (k : ℤ),
      (∀ n, 1 ≤ n → n ≤ N → 0 ≤ NormalizedRealModularForm.coeff f n) →
        ∀ n, 0 ≤ NormalizedRealModularForm.coeff f n := by sorry
