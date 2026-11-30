-- Prove2me | Theorems.hex_ea.hex_d7.Thm_P2M_Octonion_mul_smul__e13f1e4f48d6
-- name    : P2M_Octonion_mul_smul__e13f1e4f48d6
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:37:07.593563+00:00
-- url     : https://prove2.me/theorems/ead76381-6bb1-43f5-9521-03ad2fc9b2f2
-- title:
--   P2 M Octonion mul smul  e13f1e4f48d6: P2 M Octonion mul smul  e13f1e4f48d6
-- statement:
--   The P2 M Octonion mul smul  e13f1e4f48d6 construction uses the P2 M Octonion mul smul  e13f1e4f48d6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Octonions.lean#L252-L253
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Octonions.lean#L252-L253

import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.NormNum
import Definitions.hex_4e.hex_78.Def_CompositionAlgebras_Octonions
set_option autoImplicit true
set_option linter.style.longLine false
noncomputable section
open Octonion
set_option maxHeartbeats 800000

theorem P2M_Octonion_mul_smul__e13f1e4f48d6 (r : ℝ) (a b : Octonion) : mul a (r • b) = r • mul a b := by sorry

alias «Octonion».«mul_smul'» := P2M_Octonion_mul_smul__e13f1e4f48d6
