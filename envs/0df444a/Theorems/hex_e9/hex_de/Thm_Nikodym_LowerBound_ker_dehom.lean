-- Prove2me | Theorems.hex_e9.hex_de.Thm_Nikodym_LowerBound_ker_dehom
-- name    : Nikodym.LowerBound.ker_dehom
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:41:42.032658+00:00
-- url     : https://prove2.me/theorems/e9de91fe-4e40-5f8d-92da-966617381e9e
-- title:
--   Lower Bound: ker dehom
-- statement:
--   Blueprint A05: `ker dehom = (X₀ - 1)`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Homogenization.lean#L375-L386
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Homogenization.lean#L375-L386

import Definitions.hex_df.hex_46.Def_Nikodym_LowerBound_Algebra_GradedLemmas
import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_39.hex_c7.Def_Nikodym_LowerBound_Algebra_Homogenization
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Module
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {d : ℕ}

theorem Nikodym.LowerBound.ker_dehom :
    RingHom.ker (dehom : MvPolynomial (Fin (d + 1)) K →ₐ[K] MvPolynomial (Fin d) K) =
      Ideal.span {X 0 - 1} := by sorry
