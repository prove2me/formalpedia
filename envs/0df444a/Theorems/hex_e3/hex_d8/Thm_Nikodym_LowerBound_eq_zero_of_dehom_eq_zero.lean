-- Prove2me | Theorems.hex_e3.hex_d8.Thm_Nikodym_LowerBound_eq_zero_of_dehom_eq_zero
-- name    : Nikodym.LowerBound.eq_zero_of_dehom_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:43:03.280983+00:00
-- url     : https://prove2.me/theorems/e3d88e8c-95db-550f-913c-80cd920ec517
-- title:
--   Lower Bound: eq zero of dehom eq zero
-- statement:
--   Node A08 (step 5): **a form with vanishing dehomogenization is zero**
--   (`homogenizeTo_dehom`).
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/DegreeUpper.lean#L217-L219
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/DegreeUpper.lean#L217-L219

import Definitions.hex_97.hex_42.Def_Nikodym_LowerBound_Algebra_FreeFiber
import Definitions.hex_1b.hex_d4.Def_Nikodym_LowerBound_Algebra_GradedNorm
import Definitions.hex_39.hex_c7.Def_Nikodym_LowerBound_Algebra_Homogenization
import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
import Definitions.hex_0f.hex_ee.Def_Nikodym_LowerBound_Hilbert_DegreeUpper
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {k : ℕ}

theorem Nikodym.LowerBound.eq_zero_of_dehom_eq_zero {m : ℕ} {s : MvPolynomial (Fin (k + 1)) K}
    (hs : s.IsHomogeneous m) (h : dehom s = 0) : s = 0 := by sorry
