-- Prove2me | Theorems.hex_e8.hex_84.Thm_CompositionAlgebra_cstar_mul_mul_polar
-- name    : CompositionAlgebra.cstar_mul_mul_polar
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:08:59.263959+00:00
-- url     : https://prove2.me/theorems/e884f10d-bcd7-491a-8f94-a3cf742268f1
-- title:
--   Composition Algebra: cstar mul mul polar
-- statement:
--   Polarisation of `cstar_mul_mul`: `x* (w y) + w* (x y) = 2⟪x,w⟫ • y`.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Doubling.lean#L84-L91
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Doubling.lean#L84-L91

import Definitions.hex_f0.hex_68.Def_CompositionAlgebras_Composition_Defs
import Definitions.hex_b5.hex_c6.Def_CompositionAlgebras_Composition_Doubling
set_option autoImplicit true
set_option linter.style.longLine false
open CompositionAlgebra
universe u
variable {C : Type u} [NonAssocRing C] [Module ℝ C]
  [IsScalarTower ℝ C C] [SMulCommClass ℝ C C] [CompositionAlgebra C] [Nontrivial C]
omit [Nontrivial C]

theorem CompositionAlgebra.cstar_mul_mul_polar (x w y : C) :
    cstar x * (w * y) + cstar w * (x * y) = (2 * ip x w) • y := by sorry
