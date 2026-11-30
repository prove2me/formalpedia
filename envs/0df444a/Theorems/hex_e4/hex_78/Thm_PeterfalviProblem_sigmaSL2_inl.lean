-- Prove2me | Theorems.hex_e4.hex_78.Thm_PeterfalviProblem_sigmaSL2_inl
-- name    : PeterfalviProblem.sigmaSL2_inl
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:31:00.340709+00:00
-- url     : https://prove2.me/theorems/e478e66d-2edd-4cbc-baa2-27221fba24d8
-- title:
--   Peterfalvi Problem: sigma SL2 inl
-- statement:
--   The Peterfalvi Problem construction uses the sigma SL2 inl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/SL2Example.lean#L322-L324
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/SL2Example.lean#L322-L324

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

theorem PeterfalviProblem.sigmaSL2_inl (hq : q ≠ 0) (a : GaloisField 2 q) :
    sigmaSL2 q hq (SemidirectProduct.inl (Multiplicative.ofAdd a)) = SL2.upper a := by sorry
