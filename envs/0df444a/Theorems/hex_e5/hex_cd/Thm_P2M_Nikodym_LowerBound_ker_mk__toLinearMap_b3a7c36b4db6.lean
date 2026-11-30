-- Prove2me | Theorems.hex_e5.hex_cd.Thm_P2M_Nikodym_LowerBound_ker_mk__toLinearMap_b3a7c36b4db6
-- name    : P2M_Nikodym_LowerBound_ker_mk__toLinearMap_b3a7c36b4db6
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:29:42.326732+00:00
-- url     : https://prove2.me/theorems/e5cd645b-70d4-524e-bee7-029cde23f15c
-- title:
--   P2 M Nikodym Lower Bound ker mk  to Linear Map b3a7c36b4db6: P2 M Nikodym Lower Bound ker mk  to Linear Map b3a7c36b4db6
-- statement:
--   Blueprint A05/B01: the kernel of the quotient map, as a `K`-linear map, is the ideal viewed as
--   a `K`-submodule.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/GradedLemmas.lean#L52-L55
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/GradedLemmas.lean#L52-L55

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_df.hex_46.Def_Nikodym_LowerBound_Algebra_GradedLemmas
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Module
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {σ : Type*}
variable {A : Type*} [CommRing A] [Algebra K A]

theorem P2M_Nikodym_LowerBound_ker_mk__toLinearMap_b3a7c36b4db6 (J : Ideal A) :
    LinearMap.ker (Ideal.Quotient.mkₐ K J).toLinearMap = J.restrictScalars K := by sorry

alias «Nikodym».«LowerBound».«ker_mkₐ_toLinearMap» := P2M_Nikodym_LowerBound_ker_mk__toLinearMap_b3a7c36b4db6
