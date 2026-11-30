-- Prove2me | Theorems.hex_ff.hex_41.Thm_PeterfalviProblem_SL2_upper_one_mem_normalizer_zpowers_elemY
-- name    : PeterfalviProblem.SL2.upper_one_mem_normalizer_zpowers_elemY
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:43:48.593688+00:00
-- url     : https://prove2.me/theorems/ff41a901-86b3-5675-9bf7-64924a704663
-- title:
--   SL2: upper one mem normalizer zpowers elem Y
-- statement:
--   `s = [[1, 1], [0, 1]]` normalizes `Q = ⟨y⟩`.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/SL2Example.lean#L233-L238
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/SL2Example.lean#L233-L238

import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Definitions.hex_0a.hex_e9.Def_PeterfalviProblem_Basic_FrobeniusGroup
import Definitions.hex_e4.hex_b5.Def_PeterfalviProblem_SL2Example
set_option autoImplicit false
open PeterfalviProblem
open Matrix
open scoped Pointwise
open PeterfalviProblem.SL2
variable {F : Type*} [Field F]
variable [CharP F 2]

theorem PeterfalviProblem.SL2.upper_one_mem_normalizer_zpowers_elemY :
    upper (1 : F) ∈ Subgroup.normalizer
      ((Subgroup.zpowers (elemY (F := F))) : Set (SpecialLinearGroup (Fin 2) F)) := by sorry
