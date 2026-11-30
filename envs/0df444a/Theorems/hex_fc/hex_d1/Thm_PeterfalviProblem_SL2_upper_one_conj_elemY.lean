-- Prove2me | Theorems.hex_fc.hex_d1.Thm_PeterfalviProblem_SL2_upper_one_conj_elemY
-- name    : PeterfalviProblem.SL2.upper_one_conj_elemY
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:43:56.426063+00:00
-- url     : https://prove2.me/theorems/fcd15b70-5cab-4b6e-bd73-62a671d2eeda
-- title:
--   SL2: upper one conj elem Y
-- statement:
--   `s y s⁻¹ = y²` for `s = [[1, 1], [0, 1]]`.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/SL2Example.lean#L225-L230
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/SL2Example.lean#L225-L230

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

theorem PeterfalviProblem.SL2.upper_one_conj_elemY :
    upper (1 : F) * elemY * (upper (1 : F))⁻¹ = elemY ^ 2 := by sorry
