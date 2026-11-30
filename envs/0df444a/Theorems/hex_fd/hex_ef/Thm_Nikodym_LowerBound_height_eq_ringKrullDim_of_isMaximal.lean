-- Prove2me | Theorems.hex_fd.hex_ef.Thm_Nikodym_LowerBound_height_eq_ringKrullDim_of_isMaximal
-- name    : Nikodym.LowerBound.height_eq_ringKrullDim_of_isMaximal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:08:56.021062+00:00
-- url     : https://prove2.me/theorems/fdeff949-68e6-5bb9-94f9-ebea653e004b
-- title:
--   Lower Bound: height eq ring Krull Dim of is Maximal
-- statement:
--   Blueprint A01 (4): **maximal ideals of an affine domain have height equal to the
--   dimension.**
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Dimension.lean#L250-L260
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Dimension.lean#L250-L260

import Mathlib
import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Ideal
variable (K : Type*) [Field K] {A : Type*} [CommRing A] [IsDomain A] [Algebra K A]
  [Algebra.FiniteType K A]
include K

theorem Nikodym.LowerBound.height_eq_ringKrullDim_of_isMaximal (𝔪 : Ideal A) (h𝔪 : 𝔪.IsMaximal) :
    (𝔪.height : WithBot ℕ∞) = ringKrullDim A := by sorry
