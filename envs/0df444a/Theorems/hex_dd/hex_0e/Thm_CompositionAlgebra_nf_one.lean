-- Prove2me | Theorems.hex_dd.hex_0e.Thm_CompositionAlgebra_nf_one
-- name    : CompositionAlgebra.nf_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:47:37.125334+00:00
-- url     : https://prove2.me/theorems/dd0e71c5-1dba-4301-a247-38672edef463
-- title:
--   Composition Algebra: nf one
-- statement:
--   `N 1 = 1`: the unit is a unit vector.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Defs.lean#L199-L203
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Defs.lean#L199-L203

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

theorem CompositionAlgebra.nf_one [Nontrivial C] : nf (1 : C) = 1 := by sorry
