-- Prove2me | Theorems.hex_dc.hex_0d.Thm_Octonion_norm_multiplicative
-- name    : Octonion.norm_multiplicative
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:19:11.283296+00:00
-- url     : https://prove2.me/theorems/dc0da472-5e4c-4aab-ab7a-ef515d800c51
-- title:
--   Octonion: norm multiplicative
-- statement:
--   The norm is multiplicative: N(ab) = N(a) N(b).
--       This is the composition algebra property, equivalent to Hurwitz's theorem.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Octonions.lean#L164-L167
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Octonions.lean#L164-L167

import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.NormNum
import Definitions.hex_4e.hex_78.Def_CompositionAlgebras_Octonions
set_option autoImplicit true
set_option linter.style.longLine false
noncomputable section
open Octonion
set_option maxHeartbeats 800000

theorem Octonion.norm_multiplicative (a b : Octonion) :
    norm_sq (mul a b) = norm_sq a * norm_sq b := by sorry
