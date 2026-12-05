-- Prove2me | Definitions.hex_e9.hex_07.Def_QIT_States_TraceNorm_Distance
-- name    : QIT_States_TraceNorm_Distance
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T02:00:11.977765+00:00
-- url     : https://prove2.me/theorems/e9073ef1-fb81-587c-b1fe-94b9d1642d53
-- title:
--   Trace distance
-- statement:
--   The trace norm (Schatten 1-norm) ‖M‖₁ = Tr √(Mᴴ M), trace distance,
--   and normalized trace distance API for finite-dimensional matrices and density
--   states. The source gate is registered under
--   `m5-trace-norm-definition-and-singular-values` and
--   `m5-trace-distance-definition-and-bounds`.
--
--   This module intentionally records only locally provable facts. Spectral trace
--   norm formulas, triangle inequalities, state upper bounds, and Fuchs-van de
--   Graaf remain downstream proof obligations.
--
--   The trace norm (Schatten 1-norm) ‖M‖₁ = Tr √(Mᴴ M). The CFC square root of the zero matrix is zero. The zero matrix has trace norm zero.
-- source:
--   https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/States/TraceNorm/Distance.lean

import Definitions.hex_3e.hex_71.Def_QIT_States_PosSqrt
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Topology.Instances.Matrix
import Mathlib.Data.Fintype.Basic

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/












/-!
# Trace distance

The trace norm (Schatten 1-norm) ‖M‖₁ = Tr √(Mᴴ M), trace distance,
and normalized trace distance API for finite-dimensional matrices and density
states. The source gate is registered under
`m5-trace-norm-definition-and-singular-values` and
`m5-trace-distance-definition-and-bounds`.

This module intentionally records only locally provable facts. Spectral trace
norm formulas, triangle inequalities, state upper bounds, and Fuchs-van de
Graaf remain downstream proof obligations.
-/


open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

open Matrix

namespace QIT

universe u

noncomputable section

variable {a : Type u} [Fintype a] [DecidableEq a]



/-- The trace norm (Schatten 1-norm) ‖M‖₁ = Tr √(Mᴴ M). -/
def traceNorm (M : CMatrix a) : ℝ :=
  (psdSqrt (Mᴴ * M)).trace.re

/-- The CFC square root of the zero matrix is zero. -/
@[simp]
theorem psdSqrt_zero : psdSqrt (0 : CMatrix a) = 0 := by
  simp [psdSqrt]





/-- The zero matrix has trace norm zero. -/
@[simp]
theorem traceNorm_zero : traceNorm (0 : CMatrix a) = 0 := by
  simp [traceNorm]

/-- The trace norm is invariant under negation. -/
@[simp]
theorem traceNorm_neg (M : CMatrix a) : traceNorm (-M) = traceNorm M := by
  simp [traceNorm]

/-- Unnormalized trace norm of the difference, `‖M - N‖₁ ∈ [0, 2]`.  The standard
QIT trace distance `½ * ‖M - N‖₁ ∈ [0, 1]` is `normalizedTraceDistance`. -/
def traceNormDistance (M N : CMatrix a) : ℝ :=
  traceNorm (M - N)

/-- Normalized trace distance, using the QIT convention `1 / 2 * ‖M - N‖₁`. -/
def normalizedTraceDistance (M N : CMatrix a) : ℝ :=
  (1 / 2 : ℝ) * traceNormDistance M N

@[simp]
theorem traceNormDistance_eq_traceNorm_sub (M N : CMatrix a) :
    traceNormDistance M N = traceNorm (M - N) :=
  rfl



@[simp]
theorem traceNormDistance_self (M : CMatrix a) : traceNormDistance M M = 0 := by
  simp [traceNormDistance]



@[simp]
theorem normalizedTraceDistance_eq (M N : CMatrix a) :
    normalizedTraceDistance M N = (1 / 2 : ℝ) * traceNormDistance M N :=
  rfl



@[simp]
theorem normalizedTraceDistance_self (M : CMatrix a) :
    normalizedTraceDistance M M = 0 := by
  simp [normalizedTraceDistance]







namespace State

/-- Unnormalized trace norm of the difference of two states' matrices,
`‖ρ.matrix - σ.matrix‖₁ ∈ [0, 2]`.  The standard QIT trace distance
`½ * ‖·‖₁ ∈ [0, 1]` is `State.normalizedTraceDistance`. -/
def traceNormDistance (rho sigma : State a) : ℝ :=
  QIT.traceNormDistance rho.matrix sigma.matrix

/-- Normalized trace distance between density states. -/
def normalizedTraceDistance (rho sigma : State a) : ℝ :=
  QIT.normalizedTraceDistance rho.matrix sigma.matrix

@[simp]
theorem traceNormDistance_eq_matrix (rho sigma : State a) :
    rho.traceNormDistance sigma = QIT.traceNormDistance rho.matrix sigma.matrix :=
  rfl



@[simp]
theorem traceNormDistance_self (rho : State a) : rho.traceNormDistance rho = 0 := by
  simp [State.traceNormDistance]



@[simp]
theorem normalizedTraceDistance_eq_matrix (rho sigma : State a) :
    rho.normalizedTraceDistance sigma =
      QIT.normalizedTraceDistance rho.matrix sigma.matrix :=
  rfl



@[simp]
theorem normalizedTraceDistance_self (rho : State a) :
    rho.normalizedTraceDistance rho = 0 := by
  simp [State.normalizedTraceDistance]



end State

end

end QIT


