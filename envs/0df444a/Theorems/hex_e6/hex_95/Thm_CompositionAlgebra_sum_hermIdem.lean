-- Prove2me | Theorems.hex_e6.hex_95.Thm_CompositionAlgebra_sum_hermIdem
-- name    : CompositionAlgebra.sum_hermIdem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:44:47.210954+00:00
-- url     : https://prove2.me/theorems/e69541af-9f22-5aea-bf4a-1e857f633416
-- title:
--   Composition Algebra: sum herm Idem
-- statement:
--   The Composition Algebra construction uses the sum herm Idem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/HermMat.lean#L320-L327
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/HermMat.lean#L320-L327

import Definitions.hex_45.hex_55.Def_CompositionAlgebras_Composition_Classification
import Definitions.hex_33.hex_9b.Def_CompositionAlgebras_Composition_HermMat
set_option autoImplicit true
set_option linter.style.longLine false
noncomputable section
universe u v w
open CompositionAlgebra
variable {ι : Type v} [Fintype ι] [DecidableEq ι] {C : Type u} [NonAssocRing C] [Module ℝ C]
  [IsScalarTower ℝ C C] [SMulCommClass ℝ C C] [CompositionAlgebra C] [Nontrivial C]

theorem CompositionAlgebra.sum_hermIdem : ∑ i : ι, (hermIdem i : HermMat ι C) = hermOne := by sorry
