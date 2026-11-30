-- Prove2me | Theorems.hex_f2.hex_21.Thm_CompositionAlgebra_IsCompSubalgebra_unit_mul_unit
-- name    : CompositionAlgebra.IsCompSubalgebra.unit_mul_unit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:27:50.021937+00:00
-- url     : https://prove2.me/theorems/f221af80-c4f8-5f43-8c49-d91512de9775
-- title:
--   Is Comp Subalgebra: unit mul unit
-- statement:
--   **Third Cayley–Dickson rule**: `(a u)(b u) = -(b* a)`.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Doubling.lean#L197-L209
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Doubling.lean#L197-L209

import Definitions.hex_f0.hex_68.Def_CompositionAlgebras_Composition_Defs
import Definitions.hex_b5.hex_c6.Def_CompositionAlgebras_Composition_Doubling
set_option autoImplicit true
set_option linter.style.longLine false
open CompositionAlgebra
universe u
variable {C : Type u} [NonAssocRing C] [Module ℝ C]
  [IsScalarTower ℝ C C] [SMulCommClass ℝ C C] [CompositionAlgebra C] [Nontrivial C]
open CompositionAlgebra.IsCompSubalgebra
variable {A : Submodule ℝ C} (hA : IsCompSubalgebra A) {u : C}
  (hu : ∀ a ∈ A, ip u a = 0) (hnu : nf u = 1)
include hA hu
include hnu
omit hnu
include hnu

theorem CompositionAlgebra.IsCompSubalgebra.unit_mul_unit {a : C} (ha : a ∈ A) {b : C} (hb : b ∈ A) :
    (a * u) * (b * u) = -(cstar b * a) := by sorry
