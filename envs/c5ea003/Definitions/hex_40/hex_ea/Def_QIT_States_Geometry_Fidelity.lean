-- Prove2me | Definitions.hex_40.hex_ea.Def_QIT_States_Geometry_Fidelity
-- name    : QIT_States_Geometry_Fidelity
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T02:00:34.331339+00:00
-- url     : https://prove2.me/theorems/40eaefb2-331c-55d7-a0d6-6dbb6c119c22
-- title:
--   Quantum fidelity
-- statement:
--   Root fidelity in the closed form F(ρ,σ) = ‖√ρ √σ‖₁, using the local
--   `State.sqrtMatrix` and the trace norm from `QIT.States.TraceNorm.Distance`. This module
--   also records the squared-fidelity convention F(ρ,σ)^2 used by the
--   Wilde/Tomamichel Uhlmann route. The squared API is only a convention layer; it
--   does not prove Uhlmann's theorem, Fuchs-van de Graaf, monotonicity, symmetry, or
--   spectral trace-norm facts.
--
--   Quantum fidelity F(ρ,σ) = ‖√ρ √σ‖₁ (trace norm of the sqrt product). Fidelity unfolds to the trace norm of the product of state square roots. Squared quantum fidelity, following the Uhlmann-route convention `F(ρ,σ)^2 = ‖√ρ √σ‖₁^2`.  This is only the local squared-fidelity API needed by the Uhlmann route; it is not Uhlmann's theorem or a proof of any maximization characterization.
-- source:
--   https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/States/Geometry/Fidelity.lean

import Definitions.hex_e9.hex_07.Def_QIT_States_TraceNorm_Distance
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
# Quantum fidelity

Root fidelity in the closed form F(ρ,σ) = ‖√ρ √σ‖₁, using the local
`State.sqrtMatrix` and the trace norm from `QIT.States.TraceNorm.Distance`. This module
also records the squared-fidelity convention F(ρ,σ)^2 used by the
Wilde/Tomamichel Uhlmann route. The squared API is only a convention layer; it
does not prove Uhlmann's theorem, Fuchs-van de Graaf, monotonicity, symmetry, or
spectral trace-norm facts.
-/


open scoped ComplexOrder MatrixOrder

open Matrix

namespace QIT

universe u

noncomputable section

variable {a : Type u} [Fintype a] [DecidableEq a]

/-- Quantum fidelity F(ρ,σ) = ‖√ρ √σ‖₁ (trace norm of the sqrt product). -/
def State.fidelity (ρ σ : State a) : ℝ :=
  traceNorm (ρ.sqrtMatrix * σ.sqrtMatrix)

/-- Fidelity unfolds to the trace norm of the product of state square roots. -/
@[simp]
theorem State.fidelity_eq_traceNorm_sqrtMatrix_mul_sqrtMatrix (ρ σ : State a) :
    ρ.fidelity σ = traceNorm (ρ.sqrtMatrix * σ.sqrtMatrix) :=
  rfl



/-- Squared quantum fidelity, following the Uhlmann-route convention
`F(ρ,σ)^2 = ‖√ρ √σ‖₁^2`.

This is only the local squared-fidelity API needed by the Uhlmann route; it is not
Uhlmann's theorem or a proof of any maximization characterization.
-/
def State.squaredFidelity (ρ σ : State a) : ℝ :=
  (ρ.fidelity σ) ^ 2

/-- Squared fidelity unfolds to the square of root fidelity. -/
@[simp]
theorem State.squaredFidelity_eq_fidelity_sq (ρ σ : State a) :
    ρ.squaredFidelity σ = (ρ.fidelity σ) ^ 2 :=
  rfl





/-- Self-fidelity reduces definitionally to the trace norm of the density matrix.

The stronger statement `ρ.fidelity ρ = 1` is not claimed here; it requires
trace-norm spectral facts outside the current fidelity layer.
-/
@[simp]
theorem State.fidelity_self_eq_traceNorm_matrix (ρ : State a) :
    ρ.fidelity ρ = traceNorm ρ.matrix := by
  simp [State.fidelity]

/-- Squared self-fidelity reduces to the squared trace norm of the density matrix.

The stronger statement `ρ.squaredFidelity ρ = 1` is not claimed here; it also
requires trace-norm spectral facts outside the current squared-fidelity layer.
-/
@[simp]
theorem State.squaredFidelity_self_eq_traceNorm_matrix_sq (ρ : State a) :
    ρ.squaredFidelity ρ = (traceNorm ρ.matrix) ^ 2 := by
  simp [State.squaredFidelity]

end

end QIT


