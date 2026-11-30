-- Prove2me | Theorems.hex_e9.hex_5d.Thm_Octonion_non_associative
-- name    : Octonion.non_associative
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T06:33:31.470504+00:00
-- url     : https://prove2.me/theorems/e95df864-be2b-4a22-a01c-ada9a9a10eb2
-- title:
--   Octonion: non associative
-- statement:
--   Octonions are NOT associative. There exist a, b, c with (ab)c != a(bc).
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Octonions.lean#L139-L145
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Octonions.lean#L139-L145

import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.NormNum
import Definitions.hex_4e.hex_78.Def_CompositionAlgebras_Octonions
set_option autoImplicit true
set_option linter.style.longLine false
noncomputable section
open Octonion

theorem Octonion.non_associative : ∃ (a b c : Octonion),
    mul (mul a b) c ≠ mul a (mul b c) := by sorry
