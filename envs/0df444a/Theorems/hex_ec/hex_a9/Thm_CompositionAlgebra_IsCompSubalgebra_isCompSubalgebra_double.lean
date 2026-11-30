-- Prove2me | Theorems.hex_ec.hex_a9.Thm_CompositionAlgebra_IsCompSubalgebra_isCompSubalgebra_double
-- name    : CompositionAlgebra.IsCompSubalgebra.isCompSubalgebra_double
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:01:18.569978+00:00
-- url     : https://prove2.me/theorems/eca962e3-b808-58e3-b2a2-6f8ab2d53605
-- title:
--   Is Comp Subalgebra: is Comp Subalgebra double
-- statement:
--   The doubled subalgebra is again a composition subalgebra. This is exactly the three
--   Cayley–Dickson rules of `Composition/Doubling.lean`, assembled.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Hurwitz.lean#L179-L196
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Hurwitz.lean#L179-L196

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

theorem CompositionAlgebra.IsCompSubalgebra.isCompSubalgebra_double : IsCompSubalgebra (double A u) := by sorry
