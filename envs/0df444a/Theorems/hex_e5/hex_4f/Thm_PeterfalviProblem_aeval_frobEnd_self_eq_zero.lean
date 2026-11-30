-- Prove2me | Theorems.hex_e5.hex_4f.Thm_PeterfalviProblem_aeval_frobEnd_self_eq_zero
-- name    : PeterfalviProblem.aeval_frobEnd_self_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:32:51.704392+00:00
-- url     : https://prove2.me/theorems/e54ff4da-01cf-5567-a915-15fb360ecd5f
-- title:
--   Peterfalvi Problem: aeval frob End self eq zero
-- statement:
--   `X^q - 1` kills every element, because the `q`-th power of the Frobenius map is the
--   identity.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Algebra/FrobeniusCyclicModule.lean#L68-L73
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Algebra/FrobeniusCyclicModule.lean#L68-L73

import Mathlib.Algebra.Module.PID
import Mathlib.Algebra.Polynomial.Module.AEval
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.AnnihilatingPolynomial
import Definitions.hex_08.hex_06.Def_PeterfalviProblem_Algebra_FrobeniusCyclicModule
set_option autoImplicit false
open PeterfalviProblem
open Polynomial
variable (p q : ℕ) [Fact p.Prime]

theorem PeterfalviProblem.aeval_frobEnd_self_eq_zero (hq0 : q ≠ 0) (y : GaloisField p q) :
    aeval (frobEnd p q) (X ^ q - 1 : (ZMod p)[X]) y = 0 := by sorry
