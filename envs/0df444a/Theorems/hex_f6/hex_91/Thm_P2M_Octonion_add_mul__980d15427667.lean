-- Prove2me | Theorems.hex_f6.hex_91.Thm_P2M_Octonion_add_mul__980d15427667
-- name    : P2M_Octonion_add_mul__980d15427667
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:36:40.693685+00:00
-- url     : https://prove2.me/theorems/f6916f78-ee35-4ff4-9b46-02ec2c491b5a
-- title:
--   P2 M Octonion add mul  980d15427667: P2 M Octonion add mul  980d15427667
-- statement:
--   The P2 M Octonion add mul  980d15427667 construction uses the P2 M Octonion add mul  980d15427667 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Octonions.lean#L244-L245
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Octonions.lean#L244-L245

import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.NormNum
import Definitions.hex_4e.hex_78.Def_CompositionAlgebras_Octonions
set_option autoImplicit true
set_option linter.style.longLine false
noncomputable section
open Octonion
set_option maxHeartbeats 800000

theorem P2M_Octonion_add_mul__980d15427667 (a b c : Octonion) : mul (a + b) c = mul a c + mul b c := by sorry

alias «Octonion».«add_mul'» := P2M_Octonion_add_mul__980d15427667
