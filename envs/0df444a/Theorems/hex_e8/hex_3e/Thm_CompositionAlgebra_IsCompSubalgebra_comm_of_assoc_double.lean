-- Prove2me | Theorems.hex_e8.hex_3e.Thm_CompositionAlgebra_IsCompSubalgebra_comm_of_assoc_double
-- name    : CompositionAlgebra.IsCompSubalgebra.comm_of_assoc_double
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:01:49.903459+00:00
-- url     : https://prove2.me/theorems/e83e25fc-8ac8-4744-ba65-91fc66a0c683
-- title:
--   Is Comp Subalgebra: comm of assoc double
-- statement:
--   If the doubled algebra is associative, `A` is commutative.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Hurwitz.lean#L277-L291
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Hurwitz.lean#L277-L291

import Definitions.hex_b5.hex_c6.Def_CompositionAlgebras_Composition_Doubling
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Dual.Lemmas
import Definitions.hex_db.hex_74.Def_CompositionAlgebras_Composition_Hurwitz
set_option autoImplicit true
set_option linter.style.longLine false
open CompositionAlgebra
universe u
variable {C : Type u} [NonAssocRing C] [Module ℝ C]
  [IsScalarTower ℝ C C] [SMulCommClass ℝ C C] [CompositionAlgebra C] [Nontrivial C]
variable [FiniteDimensional ℝ C]
open CompositionAlgebra.IsCompSubalgebra
variable {A : Submodule ℝ C} (hA : IsCompSubalgebra A) {u : C}
  (hu : ∀ a ∈ A, ip u a = 0) (hnu : nf u = 1)
include hA
include hu hnu
omit [FiniteDimensional ℝ C]

theorem CompositionAlgebra.IsCompSubalgebra.comm_of_assoc_double
    (h : ∀ x ∈ double A u, ∀ y ∈ double A u, ∀ z ∈ double A u, (x * y) * z = x * (y * z)) :
    ∀ x ∈ A, ∀ y ∈ A, x * y = y * x := by sorry
