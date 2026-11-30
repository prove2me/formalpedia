-- Prove2me | Theorems.hex_ff.hex_7f.Thm_Nikodym_LowerBound_exists_homogeneous_fraction_basis
-- name    : Nikodym.LowerBound.exists_homogeneous_fraction_basis
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:23:58.235216+00:00
-- url     : https://prove2.me/theorems/ff7f501d-a426-58bc-a285-354cfc9d4341
-- title:
--   Lower Bound: exists homogeneous fraction basis
-- statement:
--   Blueprint A06′: **homogeneous rational basis.** In the shared setting (`J` a homogeneous prime,
--   `𝔪ₙ ^ N ≤ J ⊔ (y)`, `S` acting faithfully on `R := Q ⧸ J` through `y`), there are homogeneous
--   elements `r : Fin Δ → R` of degrees `e`, linearly independent over `S`, whose images in
--   `FractionRing R` form a basis over `FractionRing S` (algebra structure `FractionRing.liftAlgebra`).
--   `Δ` is the generic rank (`finrank_fractionRing_eq_of_basis`) and `0 < Δ`
--   (`pos_of_basis_fractionRing`).
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/FreeFiber.lean#L296-L318
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/FreeFiber.lean#L296-L318

import Definitions.hex_a7.hex_2a.Def_Nikodym_LowerBound_Algebra_NormalizationSetting
import Definitions.hex_97.hex_42.Def_Nikodym_LowerBound_Algebra_FreeFiber
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {n s : ℕ} {J : Ideal (MvPolynomial (Fin n) K)}
  {y : Fin s → MvPolynomial (Fin n) K}
attribute [local instance] FractionRing.liftAlgebra MvPolynomial.gradedAlgebra
set_option synthInstance.maxHeartbeats 200000

theorem Nikodym.LowerBound.exists_homogeneous_fraction_basis [J.IsPrime]
    (hJh : J.IsHomogeneous (homogeneousSubmodule (Fin n) K)) {N : ℕ}
    (hy : ∀ i, (y i).IsHomogeneous 1)
    (hN : idealOfVars (Fin n) K ^ N ≤ J ⊔ Ideal.span (Set.range y))
    [Algebra (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J)]
    [FaithfulSMul (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J)]
    (halg : algebraMap (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J) =
      (MvPolynomial.aeval fun i ↦ Ideal.Quotient.mk J (y i)).toRingHom) :
    ∃ (Δ : ℕ) (r : Fin Δ → MvPolynomial (Fin n) K ⧸ J) (e : Fin Δ → ℕ),
      (∀ i, IsHomogeneousElem J (r i) (e i)) ∧
      LinearIndependent (MvPolynomial (Fin s) K) r ∧
      ∃ b : Module.Basis (Fin Δ) (FractionRing (MvPolynomial (Fin s) K))
          (FractionRing (MvPolynomial (Fin n) K ⧸ J)),
        ∀ i, b i = algebraMap (MvPolynomial (Fin n) K ⧸ J) _ (r i) := by sorry
