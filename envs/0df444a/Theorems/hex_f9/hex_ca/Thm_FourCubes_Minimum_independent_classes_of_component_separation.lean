-- Prove2me | Theorems.hex_f9.hex_ca.Thm_FourCubes_Minimum_independent_classes_of_component_separation
-- name    : FourCubes.Minimum.independent_classes_of_component_separation
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T22:33:02.239637+00:00
-- url     : https://prove2.me/theorems/f9cace66-f6cd-5bec-93ec-7190090619ff
-- title:
--   Independence of table classes modulo an ideal square
-- statement:
--   Let table entries t_i in a K-algebra be nonzero. Suppose a K-linear projection for each i fixes t_i, kills all other table entries, and vanishes on I². The images of the t_i in the K-linear quotient by I² are linearly independent.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/MinimumGradedSquare.lean#L43-L72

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

set_option autoImplicit false

namespace FourCubes.Minimum

section GradedSquare

variable {K A Γ : Type*} [Field K] [CommRing A] [Algebra K A] [AddMonoid Γ]



omit [AddMonoid Γ] in
/-- Components annihilating the ideal square separate the corresponding
nonzero homogeneous elements in the ambient quotient. When the elements
lie in the origin ideal this also separates their cotangent classes. -/
theorem independent_classes_of_component_separation {ι : Type*} [Fintype ι]
    (I : Ideal A) (degree : ι → Γ) (project : Γ → A →ₗ[K] A)
    (table : ι → A) (hne : ∀ i, table i ≠ 0)
    (hselect : ∀ i, project (degree i) (table i) = table i)
    (hother : ∀ i j, j ≠ i → project (degree i) (table j) = 0)
    (hvanish : ∀ i x, x ∈ I ^ 2 → project (degree i) x = 0) :
    LinearIndependent K (fun i => (I ^ 2).mkQ (table i)) := by sorry

end GradedSquare



open MvPolynomial

































































section Augmentation

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]









end Augmentation

section Intersection

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
    (ω : K) (includePoly : MvPolynomial TestVariable K →ₐ[K] F)

local notation "R₀" => minimumIntersection ω includePoly






































end Intersection
end FourCubes.Minimum
