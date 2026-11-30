-- Prove2me | Theorems.hex_de.hex_3e.Thm_Octonion_conj_smul
-- name    : Octonion.conj_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T04:12:59.413063+00:00
-- url     : https://prove2.me/theorems/de3eda35-4aaa-4c8a-a286-94dcba7e97f0
-- title:
--   Octonion: conj smul
-- statement:
--   Conjugation is `ℝ`-homogeneous; with `conj_add`, `conj` is `ℝ`-linear.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/OctonionModule.lean#L74-L75
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/OctonionModule.lean#L74-L75

import Definitions.hex_60.hex_6f.Def_CompositionAlgebras_OctonionTrace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Definitions.hex_bc.hex_59.Def_CompositionAlgebras_OctonionModule
set_option autoImplicit true
set_option linter.style.longLine false
noncomputable section
open Octonion

theorem Octonion.conj_smul (r : ℝ) (x : Octonion) : conj (r • x) = r • conj x := by sorry
