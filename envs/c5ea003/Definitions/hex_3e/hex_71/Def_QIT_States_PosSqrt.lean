-- Prove2me | Definitions.hex_3e.hex_71.Def_QIT_States_PosSqrt
-- name    : QIT_States_PosSqrt
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T01:59:50.205991+00:00
-- url     : https://prove2.me/theorems/3e716a1d-f836-512e-9235-2298bd52fe67
-- title:
--   State square roots
-- statement:
--   State-facing wrapper around the matrix positive semidefinite square-root API.
--   The underlying matrix construction and support lemmas live in
--   `QIT.Util.Matrix.PosSqrt`.
--
--   The positive semidefinite square-root matrix of a density state. A state's square-root matrix is Hermitian. A state's square-root matrix squares back to the state's density matrix.
-- source:
--   https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/States/PosSqrt.lean

import Definitions.hex_cb.hex_39.Def_QIT_Core_State
import Definitions.hex_78.hex_1c.Def_QIT_Util_Matrix_PosSqrt
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Fintype.Basic

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/






/-!
# State square roots

State-facing wrapper around the matrix positive semidefinite square-root API.
The underlying matrix construction and support lemmas live in
`QIT.Util.Matrix.PosSqrt`.
-/


open scoped ComplexOrder MatrixOrder

namespace QIT

universe u

noncomputable section

variable {a : Type u} [Fintype a] [DecidableEq a]

namespace State

/-- The positive semidefinite square-root matrix of a density state. -/
def sqrtMatrix (rho : State a) : CMatrix a :=
  psdSqrt rho.matrix



/-- A state's square-root matrix is Hermitian. -/
theorem sqrtMatrix_isHermitian (rho : State a) :
    rho.sqrtMatrix.IsHermitian :=
  psdSqrt_isHermitian rho.matrix

/-- A state's square-root matrix squares back to the state's density matrix. -/
@[simp]
theorem sqrtMatrix_mul_self (rho : State a) :
    rho.sqrtMatrix * rho.sqrtMatrix = rho.matrix :=
  psdSqrt_mul_self_of_posSemidef rho.pos

end State

end

end QIT


