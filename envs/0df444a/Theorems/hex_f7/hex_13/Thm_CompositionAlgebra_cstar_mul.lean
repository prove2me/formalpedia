-- Prove2me | Theorems.hex_f7.hex_13.Thm_CompositionAlgebra_cstar_mul
-- name    : CompositionAlgebra.cstar_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:55:51.459526+00:00
-- url     : https://prove2.me/theorems/f713823c-1009-4f66-bcc8-f32738fbd23b
-- title:
--   Composition Algebra: cstar mul
-- statement:
--   Conjugation is an **anti-automorphism**: `(x y)* = y* x*`.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Defs.lean#L296-L305
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Defs.lean#L296-L305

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

theorem CompositionAlgebra.cstar_mul (x y : C) : cstar (x * y) = cstar y * cstar x := by sorry
