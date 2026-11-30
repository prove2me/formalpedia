-- Prove2me | Theorems.hex_e0.hex_ce.Thm_PeterfalviProblem_mem_primeLine_two
-- name    : PeterfalviProblem.mem_primeLine_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:32:39.005873+00:00
-- url     : https://prove2.me/theorems/e0cea9c6-75d1-51ef-bceb-f28ff23b6ea7
-- title:
--   Peterfalvi Problem: mem prime Line two
-- statement:
--   For `p = 2` the prime field is `𝔽₂ = {0, 1}`, so `P₀ = {1, x}` with `x = inl 1`.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/SL2Example.lean#L351-L362
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/SL2Example.lean#L351-L362

import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Definitions.hex_0a.hex_e9.Def_PeterfalviProblem_Basic_FrobeniusGroup
import Definitions.hex_e4.hex_b5.Def_PeterfalviProblem_SL2Example
set_option autoImplicit false
open PeterfalviProblem
open Matrix
open scoped Pointwise
variable (q : ℕ)

theorem PeterfalviProblem.mem_primeLine_two {g : normOneFrobeniusGroup 2 q} (hg : g ∈ primeLine 2 q) :
    g = 1 ∨ g = primeLineGenerator 2 q := by sorry
