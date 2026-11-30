-- Prove2me | Theorems.hex_ff.hex_85.Thm_PeterfalviProblem_SL2_upper_mul_torus_eq_one_iff
-- name    : PeterfalviProblem.SL2.upper_mul_torus_eq_one_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:44:04.301913+00:00
-- url     : https://prove2.me/theorems/ff85cd65-d5fe-57a0-8eed-b8fe2cee4126
-- title:
--   SL2: upper mul torus eq one iff
-- statement:
--   `[[1, a], [0, 1]] · [[u, 0], [0, u⁻¹]] = 1` only when `a = 0` and `u = 1`. This gives the
--   injectivity of `σ`.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/SL2Example.lean#L150-L164
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/SL2Example.lean#L150-L164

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

theorem PeterfalviProblem.SL2.upper_mul_torus_eq_one_iff (a : F) (u : Fˣ) :
    upper a * torus u = 1 ↔ a = 0 ∧ u = 1 := by sorry
