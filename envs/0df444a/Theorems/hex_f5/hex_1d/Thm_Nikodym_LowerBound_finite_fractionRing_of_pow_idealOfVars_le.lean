-- Prove2me | Theorems.hex_f5.hex_1d.Thm_Nikodym_LowerBound_finite_fractionRing_of_pow_idealOfVars_le
-- name    : Nikodym.LowerBound.finite_fractionRing_of_pow_idealOfVars_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:51:33.083064+00:00
-- url     : https://prove2.me/theorems/f51db5c6-576e-45b0-84d5-c1de2eac788c
-- title:
--   Lower Bound: finite fraction Ring of pow ideal Of Vars le
-- statement:
--   Node A07′: **the fraction field of `R` is finite-dimensional over the fraction field of `S`.**
--   `R` is a finite `S`-module (A02.h), and a finite `S`-spanning set of `R` spans `Frac R` over
--   `Frac S` because `R` is algebraic over `S`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/GradedNorm.lean#L222-L254
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/GradedNorm.lean#L222-L254

import Definitions.hex_a7.hex_2a.Def_Nikodym_LowerBound_Algebra_NormalizationSetting
import Definitions.hex_1b.hex_d4.Def_Nikodym_LowerBound_Algebra_GradedNorm
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {n s : ℕ} {J : Ideal (MvPolynomial (Fin n) K)}
  {y : Fin s → MvPolynomial (Fin n) K}
set_option synthInstance.maxHeartbeats 80000

theorem Nikodym.LowerBound.finite_fractionRing_of_pow_idealOfVars_le
    (hJh : J.IsHomogeneous (homogeneousSubmodule (Fin n) K)) (hy : ∀ i, (y i).IsHomogeneous 1)
    {N : ℕ} (hN : idealOfVars (Fin n) K ^ N ≤ J ⊔ Ideal.span (Set.range y)) [J.IsPrime]
    [Algebra (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J)]
    (halg : algebraMap (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J) =
      (MvPolynomial.aeval fun i ↦ Ideal.Quotient.mk J (y i)).toRingHom)
    [Algebra (FractionRing (MvPolynomial (Fin s) K)) (FractionRing (MvPolynomial (Fin n) K ⧸ J))]
    [IsScalarTower (MvPolynomial (Fin s) K) (FractionRing (MvPolynomial (Fin s) K))
      (FractionRing (MvPolynomial (Fin n) K ⧸ J))] :
    Module.Finite (FractionRing (MvPolynomial (Fin s) K))
      (FractionRing (MvPolynomial (Fin n) K ⧸ J)) := by sorry
