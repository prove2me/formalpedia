-- Prove2me | Theorems.hex_ec.hex_11.Thm_Nikodym_LowerBound_norm_isHomogeneous
-- name    : Nikodym.LowerBound.norm_isHomogeneous
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:10:43.412105+00:00
-- url     : https://prove2.me/theorems/ec11d7b0-765c-5146-947b-2f35ef1d5970
-- title:
--   Lower Bound: norm is Homogeneous
-- statement:
--   Node A07′: **the norm of a homogeneous element of degree `t` is a form of degree
--   `t * [Frac R : Frac S]`.** The scaling automorphisms `σ_u` of `R` and `τ_u` of `S` extend to the
--   fraction fields compatibly with `algebraMap (Frac S) (Frac R)`, so
--   `τ_u (N F) = N (σ_u F) = N (u ^ t • F) = u ^ (t Δ) N F`; conclude with
--   `isHomogeneous_of_forall_scaleEquiv_eq`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/GradedNorm.lean#L295-L354
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/GradedNorm.lean#L295-L354

import Definitions.hex_a7.hex_2a.Def_Nikodym_LowerBound_Algebra_NormalizationSetting
import Definitions.hex_1b.hex_d4.Def_Nikodym_LowerBound_Algebra_GradedNorm
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {n s : ℕ} {J : Ideal (MvPolynomial (Fin n) K)}
  {y : Fin s → MvPolynomial (Fin n) K}
set_option synthInstance.maxHeartbeats 80000

theorem Nikodym.LowerBound.norm_isHomogeneous [Infinite K]
    (hJh : J.IsHomogeneous (homogeneousSubmodule (Fin n) K)) (hy : ∀ i, (y i).IsHomogeneous 1)
    [J.IsPrime] [Algebra (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J)]
    (halg : algebraMap (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J) =
      (MvPolynomial.aeval fun i ↦ Ideal.Quotient.mk J (y i)).toRingHom)
    [Algebra (FractionRing (MvPolynomial (Fin s) K)) (FractionRing (MvPolynomial (Fin n) K ⧸ J))]
    [IsScalarTower (MvPolynomial (Fin s) K) (FractionRing (MvPolynomial (Fin s) K))
      (FractionRing (MvPolynomial (Fin n) K ⧸ J))]
    {F : MvPolynomial (Fin n) K ⧸ J} {t : ℕ} (hF : IsHomogeneousElem J F t)
    {c : MvPolynomial (Fin s) K}
    (hc : algebraMap (MvPolynomial (Fin s) K) (FractionRing (MvPolynomial (Fin s) K)) c =
      Algebra.norm (FractionRing (MvPolynomial (Fin s) K))
        (algebraMap (MvPolynomial (Fin n) K ⧸ J) (FractionRing (MvPolynomial (Fin n) K ⧸ J)) F)) :
    c.IsHomogeneous (t * Module.finrank (FractionRing (MvPolynomial (Fin s) K))
      (FractionRing (MvPolynomial (Fin n) K ⧸ J))) := by sorry
