-- Prove2me | Theorems.hex_f2.hex_ce.Thm_Nikodym_LowerBound_homogenization_isHomogeneous
-- name    : Nikodym.LowerBound.homogenization_isHomogeneous
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:37:02.845464+00:00
-- url     : https://prove2.me/theorems/f2ce7167-c833-5840-b190-64a80bb6c1b8
-- title:
--   Lower Bound: homogenization is Homogeneous
-- statement:
--   Blueprint A05: `Iʰ` is a homogeneous ideal.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Homogenization.lean#L245-L247
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Homogenization.lean#L245-L247

import Definitions.hex_df.hex_46.Def_Nikodym_LowerBound_Algebra_GradedLemmas
import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_39.hex_c7.Def_Nikodym_LowerBound_Algebra_Homogenization
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Module
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {d : ℕ}
variable (I : Ideal (MvPolynomial (Fin d) K))

theorem Nikodym.LowerBound.homogenization_isHomogeneous :
    (homogenization I).IsHomogeneous (homogeneousSubmodule (Fin (d + 1)) K) := by sorry
