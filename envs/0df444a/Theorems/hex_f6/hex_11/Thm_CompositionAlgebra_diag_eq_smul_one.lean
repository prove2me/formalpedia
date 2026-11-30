-- Prove2me | Theorems.hex_f6.hex_11.Thm_CompositionAlgebra_diag_eq_smul_one
-- name    : CompositionAlgebra.diag_eq_smul_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:45:24.798846+00:00
-- url     : https://prove2.me/theorems/f6118e6a-2a37-5c22-8e4a-d908076584d3
-- title:
--   Composition Algebra: diag eq smul one
-- statement:
--   **The diagonal of a hermitian matrix is real.**  A consequence of the `i = j` instance of the
--   hermitian condition, not an extra axiom.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/HermMat.lean#L167-L169
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/HermMat.lean#L167-L169

import Definitions.hex_45.hex_55.Def_CompositionAlgebras_Composition_Classification
import Definitions.hex_33.hex_9b.Def_CompositionAlgebras_Composition_HermMat
set_option autoImplicit true
set_option linter.style.longLine false
noncomputable section
universe u v w
open CompositionAlgebra
variable {ι : Type v} {C : Type u} [NonAssocRing C] [Module ℝ C] [IsScalarTower ℝ C C]
  [SMulCommClass ℝ C C] [CompositionAlgebra C]

theorem CompositionAlgebra.diag_eq_smul_one (A : HermMat ι C) (i : ι) :
    (A : Matrix ι ι C) i i = ip ((A : Matrix ι ι C) i i) 1 • (1 : C) := by sorry
