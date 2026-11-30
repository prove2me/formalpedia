-- Prove2me | Theorems.hex_f7.hex_9e.Thm_CompositionAlgebra_nf_smul
-- name    : CompositionAlgebra.nf_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:47:07.605149+00:00
-- url     : https://prove2.me/theorems/f79e81a2-038b-43fa-94d4-fb2536ef3d46
-- title:
--   Composition Algebra: nf smul
-- statement:
--   The Composition Algebra construction uses the nf smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Defs.lean#L119-L121
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Defs.lean#L119-L121

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Definitions.hex_f0.hex_68.Def_CompositionAlgebras_Composition_Defs
set_option autoImplicit true
set_option linter.style.longLine false
universe u
open CompositionAlgebra
variable {C : Type u} [NonAssocRing C] [Module ℝ C]
  [IsScalarTower ℝ C C] [SMulCommClass ℝ C C] [CompositionAlgebra C]

theorem CompositionAlgebra.nf_smul (r : ℝ) (x : C) : nf (r • x) = r ^ 2 * nf x := by sorry
