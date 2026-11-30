-- Prove2me | Theorems.hex_ec.hex_f1.Thm_Nikodym_LowerBound_homogeneousComponent_mem_of_mem_tangentIdeal
-- name    : Nikodym.LowerBound.homogeneousComponent_mem_of_mem_tangentIdeal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:46:38.087023+00:00
-- url     : https://prove2.me/theorems/ecf10704-08f6-4433-ba92-51afd0bdcab8
-- title:
--   Lower Bound: homogeneous Component mem of mem tangent Ideal
-- statement:
--   Blueprint J01 (key step): every degree-`n` homogeneous component of an element of the
--   tangent-cone ideal lies in `I ⊔ 𝔪 ^ (n + 1)`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/LocalParameters.lean#L101-L130
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/LocalParameters.lean#L101-L130

import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_5a.hex_aa.Def_Nikodym_LowerBound_Algebra_LocalParameters
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
open scoped Pointwise
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {d : ℕ}
variable (I : Ideal (MvPolynomial (Fin d) K))
variable {I}

theorem Nikodym.LowerBound.homogeneousComponent_mem_of_mem_tangentIdeal {F : MvPolynomial (Fin d) K}
    (hF : F ∈ tangentIdeal I) (n : ℕ) :
    homogeneousComponent n F ∈ I ⊔ idealOfVars (Fin d) K ^ (n + 1) := by sorry
