-- Prove2me | Theorems.hex_f5.hex_b0.Thm_Nikodym_LowerBound_comap_dehom_eq
-- name    : Nikodym.LowerBound.comap_dehom_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:41:48.644136+00:00
-- url     : https://prove2.me/theorems/f5b05ab9-52dc-5c48-b9ac-728fde0cad7c
-- title:
--   Lower Bound: comap dehom eq
-- statement:
--   Blueprint A05: `dehom⁻¹(I) = Iʰ + (X₀ - 1)`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Homogenization.lean#L389-L405
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Homogenization.lean#L389-L405

import Definitions.hex_df.hex_46.Def_Nikodym_LowerBound_Algebra_GradedLemmas
import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_39.hex_c7.Def_Nikodym_LowerBound_Algebra_Homogenization
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Module
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {d : ℕ}

theorem Nikodym.LowerBound.comap_dehom_eq (I : Ideal (MvPolynomial (Fin d) K)) :
    I.comap dehom = homogenization I ⊔ Ideal.span {X 0 - 1} := by sorry
