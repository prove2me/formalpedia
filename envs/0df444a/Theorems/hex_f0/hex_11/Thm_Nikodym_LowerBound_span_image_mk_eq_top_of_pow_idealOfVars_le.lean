-- Prove2me | Theorems.hex_f0.hex_11.Thm_Nikodym_LowerBound_span_image_mk_eq_top_of_pow_idealOfVars_le
-- name    : Nikodym.LowerBound.span_image_mk_eq_top_of_pow_idealOfVars_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:15:52.426051+00:00
-- url     : https://prove2.me/theorems/f011ec74-9a91-5015-b1e5-3e4a9eba3c30
-- title:
--   Lower Bound: span image mk eq top of pow ideal Of Vars le
-- statement:
--   Blueprint A02.h: **graded Nakayama, spanning set.** Let `S := MvPolynomial (Fin s) K` act on
--   `Q ⧸ J` through `X i ↦ mk J (y i)` (an arbitrary algebra structure with this `algebraMap`). If
--   `𝔪ₙ ^ N ≤ J ⊔ (y)`, then `Q ⧸ J` is spanned over `S` by the classes of finitely many forms of
--   degree `< N` (the monomials of degree `< N`).
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/LinearNormalization.lean#L363-L432
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/LinearNormalization.lean#L363-L432

import Definitions.hex_a1.hex_d5.Def_Nikodym_LowerBound_Algebra_DimensionExtra
import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Ideal
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {n : ℕ}
set_option synthInstance.maxHeartbeats 80000

theorem Nikodym.LowerBound.span_image_mk_eq_top_of_pow_idealOfVars_le {J : Ideal (MvPolynomial (Fin n) K)}
    (hJh : J.IsHomogeneous (homogeneousSubmodule (Fin n) K)) {s N : ℕ}
    {y : Fin s → MvPolynomial (Fin n) K} (hy : ∀ i, (y i).IsHomogeneous 1)
    (hN : idealOfVars (Fin n) K ^ N ≤ J ⊔ Ideal.span (Set.range y))
    [Algebra (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J)]
    (halg : algebraMap (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J) =
      (MvPolynomial.aeval fun i ↦ Ideal.Quotient.mk J (y i)).toRingHom) :
    ∃ gens : Finset (MvPolynomial (Fin n) K), (∀ g ∈ gens, ∃ u < N, g.IsHomogeneous u) ∧
      Submodule.span (MvPolynomial (Fin s) K) (Ideal.Quotient.mk J '' gens) = ⊤ := by sorry
