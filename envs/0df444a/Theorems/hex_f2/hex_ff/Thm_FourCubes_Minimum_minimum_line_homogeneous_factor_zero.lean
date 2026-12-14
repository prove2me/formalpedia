-- Prove2me | Theorems.hex_f2.hex_ff.Thm_FourCubes_Minimum_minimum_line_homogeneous_factor_zero
-- name    : FourCubes.Minimum.minimum_line_homogeneous_factor_zero
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T22:37:59.913197+00:00
-- url     : https://prove2.me/theorems/f2ffdc86-18e2-560a-a1f3-8d1ba3d80ab1
-- title:
--   A positive exceptional-only factor forces a joining-degree linear component to vanish
-- statement:
--   Let ω be an Eisenstein root with injective coefficient-pair evaluation and let inc be an injective polynomial inclusion. Let p be in the intersection, homogeneous of weight d with U-degree one. For distinct i,j, suppose c+d on the first six slots is zero at i,j and one elsewhere, for c∈N^6 with at least one positive coordinate. Then p=0.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/MinimumGradedSquare.lean#L682-L724

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Order.PiLex
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Definitions.hex_bd.hex_85.Def_FourCubesMinimum_FourCubes_Forward
import Definitions.hex_f4.hex_1e.Def_FourCubesMinimum_FourCubes_MinimumCotangent
import Definitions.hex_a8.hex_87.Def_FourCubesMinimum_FourCubes_MinimumIntersection
import Definitions.hex_9c.hex_5d.Def_FourCubesMinimum_FourCubes_MinimumGradedSquare
import Theorems.hex_f2.hex_69.Thm_FourCubes_Minimum_line_degree_loses_third_slot
import Theorems.hex_c6.hex_db.Thm_FourCubes_Minimum_linear_intersection_missing_slot
import Theorems.hex_b8.hex_d2.Thm_FourCubes_Minimum_minimum_intersection_linear_shape
import Theorems.hex_8d.hex_7e.Thm_FourCubes_Minimum_minimum_linearNumerator_eq_sum
import Theorems.hex_08.hex_5c.Thm_FourCubes_Minimum_minimum_linear_form_zero

set_option autoImplicit false

namespace FourCubes.Minimum

section GradedSquare

variable {K A Γ : Type*} [Field K] [CommRing A] [Algebra K A] [AddMonoid Γ]





end GradedSquare



open MvPolynomial






























































/-- Connect the actual U-linear shape to the divisibility test for a line
degree. A genuine U-linear factor must vanish when the other factor has a
positive e degree and the product has the weight of the joining line. -/
theorem minimum_line_homogeneous_factor_zero {K F : Type*} [Field K] [Field F] [Algebra K F]
    (ω : K) (hω : ω^2 + ω + 1 = 0) (hbasis : Function.Injective (eisensteinValue ω))
    (includePoly : MvPolynomial TestVariable K →ₐ[K] F)
    (hinj : Function.Injective includePoly) {p : MvPolynomial TestVariable K}
    (hp : p ∈ minimumIntersection ω includePoly) {d : Fin 7 → ℕ}
    (hhom : p.IsWeightedHomogeneous minimumVariableWeight d) (hU : d 6 = 1)
    {i j : Fin 6} (hij : i ≠ j) (constantWeight : Fin 6 → ℕ)
    (hweight : ∀ k, constantWeight k + d ⟨k.val, by omega⟩ =
      if k = i ∨ k = j then 0 else 1)
    (hpositive : ∃ k, 0 < constantWeight k) : p = 0 := by sorry


section Augmentation

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]









end Augmentation

section Intersection

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
    (ω : K) (includePoly : MvPolynomial TestVariable K →ₐ[K] F)

local notation "R₀" => minimumIntersection ω includePoly






































end Intersection
end FourCubes.Minimum
