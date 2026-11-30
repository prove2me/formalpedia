-- Prove2me | Theorems.hex_e1.hex_23.Thm_CompositionAlgebra_jmul_hermOne_left
-- name    : CompositionAlgebra.jmul_hermOne_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:46:02.761653+00:00
-- url     : https://prove2.me/theorems/e1235294-702d-4987-a154-b1822e1c5748
-- title:
--   Composition Algebra: jmul herm One left
-- statement:
--   The Composition Algebra construction uses the jmul herm One left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/HermMat.lean#L262-L266
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/HermMat.lean#L262-L266

import Definitions.hex_45.hex_55.Def_CompositionAlgebras_Composition_Classification
import Definitions.hex_33.hex_9b.Def_CompositionAlgebras_Composition_HermMat
set_option autoImplicit true
set_option linter.style.longLine false
noncomputable section
universe u v w
open CompositionAlgebra
variable {ι : Type v} [Fintype ι] [DecidableEq ι] {C : Type u} [NonAssocRing C] [Module ℝ C]
  [IsScalarTower ℝ C C] [SMulCommClass ℝ C C] [CompositionAlgebra C] [Nontrivial C]

theorem CompositionAlgebra.jmul_hermOne_left (A : HermMat ι C) : jmul hermOne A = A := by sorry
