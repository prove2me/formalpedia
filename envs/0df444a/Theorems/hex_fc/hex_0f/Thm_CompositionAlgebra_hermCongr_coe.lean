-- Prove2me | Theorems.hex_fc.hex_0f.Thm_CompositionAlgebra_hermCongr_coe
-- name    : CompositionAlgebra.hermCongr_coe
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:44:30.918793+00:00
-- url     : https://prove2.me/theorems/fc0fe44e-2cd6-56aa-82a1-26d1bb0b1108
-- title:
--   Composition Algebra: herm Congr coe
-- statement:
--   The Composition Algebra construction uses the herm Congr coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/HermMat.lean#L452-L453
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/HermMat.lean#L452-L453

import Definitions.hex_45.hex_55.Def_CompositionAlgebras_Composition_Classification
import Definitions.hex_33.hex_9b.Def_CompositionAlgebras_Composition_HermMat
set_option autoImplicit true
set_option linter.style.longLine false
noncomputable section
universe u v w
open CompositionAlgebra
variable {C : Type u} [NonAssocRing C] [Module ℝ C] [IsScalarTower ℝ C C] [SMulCommClass ℝ C C]
  [CompositionAlgebra C]
variable {D : Type w} [NonAssocRing D] [Module ℝ D] [IsScalarTower ℝ D D] [SMulCommClass ℝ D D]
  [CompositionAlgebra D]
variable {ι : Type v} [Fintype ι]

theorem CompositionAlgebra.hermCongr_coe {f : C ≃ₗ[ℝ] D} (hf : IsCompIso f) (A : HermMat ι C) :
    ((hermCongr (ι := ι) hf A : HermMat ι D) : Matrix ι ι D) = (A : Matrix ι ι C).map f := by sorry

attribute [defeq] CompositionAlgebra.hermCongr_coe
