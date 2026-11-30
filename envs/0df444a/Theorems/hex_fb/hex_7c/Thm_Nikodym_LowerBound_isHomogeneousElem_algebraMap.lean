-- Prove2me | Theorems.hex_fb.hex_7c.Thm_Nikodym_LowerBound_isHomogeneousElem_algebraMap
-- name    : Nikodym.LowerBound.isHomogeneousElem_algebraMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:05:33.842707+00:00
-- url     : https://prove2.me/theorems/fb7c74bc-885c-527a-85af-804aea625a38
-- title:
--   Lower Bound: is Homogeneous Elem algebra Map
-- statement:
--   Blueprint A06′: in the shared setting, **`algebraMap S R` sends a form of degree `e` to a
--   homogeneous element of degree `e`**, since the `y i` are linear forms.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/FreeFiber.lean#L277-L283
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/FreeFiber.lean#L277-L283

import Definitions.hex_a7.hex_2a.Def_Nikodym_LowerBound_Algebra_NormalizationSetting
import Definitions.hex_97.hex_42.Def_Nikodym_LowerBound_Algebra_FreeFiber
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {n s : ℕ} {J : Ideal (MvPolynomial (Fin n) K)}
  {y : Fin s → MvPolynomial (Fin n) K}
attribute [local instance] FractionRing.liftAlgebra MvPolynomial.gradedAlgebra

theorem Nikodym.LowerBound.isHomogeneousElem_algebraMap (hy : ∀ i, (y i).IsHomogeneous 1)
    [Algebra (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J)]
    (halg : algebraMap (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J) =
      (MvPolynomial.aeval fun i ↦ Ideal.Quotient.mk J (y i)).toRingHom)
    {p : MvPolynomial (Fin s) K} {e : ℕ} (hp : p.IsHomogeneous e) :
    IsHomogeneousElem J (algebraMap (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J) p) e := by sorry
