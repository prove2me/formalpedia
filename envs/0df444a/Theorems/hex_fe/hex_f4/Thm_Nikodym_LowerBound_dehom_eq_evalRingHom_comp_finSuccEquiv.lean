-- Prove2me | Theorems.hex_fe.hex_f4.Thm_Nikodym_LowerBound_dehom_eq_evalRingHom_comp_finSuccEquiv
-- name    : Nikodym.LowerBound.dehom_eq_evalRingHom_comp_finSuccEquiv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:41:32.776947+00:00
-- url     : https://prove2.me/theorems/fef491aa-af9c-5b6f-9c0c-6ad6caec2b41
-- title:
--   Lower Bound: dehom eq eval Ring Hom comp fin Succ Equiv
-- statement:
--   Blueprint A05: `dehom` is evaluation at `X₀ = 1` after `finSuccEquiv`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Homogenization.lean#L358-L372
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Homogenization.lean#L358-L372

import Definitions.hex_df.hex_46.Def_Nikodym_LowerBound_Algebra_GradedLemmas
import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_39.hex_c7.Def_Nikodym_LowerBound_Algebra_Homogenization
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Module
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {d : ℕ}

theorem Nikodym.LowerBound.dehom_eq_evalRingHom_comp_finSuccEquiv :
    (dehom (K := K) (d := d)).toRingHom =
      (Polynomial.evalRingHom (1 : MvPolynomial (Fin d) K)).comp
        (finSuccEquiv K d :
          MvPolynomial (Fin (d + 1)) K →+* Polynomial (MvPolynomial (Fin d) K)) := by sorry
