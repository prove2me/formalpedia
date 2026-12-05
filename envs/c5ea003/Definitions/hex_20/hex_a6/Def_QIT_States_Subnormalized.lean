-- Prove2me | Definitions.hex_20.hex_a6.Def_QIT_States_Subnormalized
-- name    : QIT_States_Subnormalized
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T02:02:18.172148+00:00
-- url     : https://prove2.me/theorems/20a61c43-5785-5205-8dd0-41cda4de00af
-- title:
--   Subnormalized finite-dimensional states
-- statement:
--   This module provides the finite-dimensional subnormalized-state carrier needed
--   by the smooth-entropy, AEP, and decoupling proof routes. A subnormalized state is
--   a positive semidefinite matrix with trace at most one. The metric layer below
--   follows the registered generalized-fidelity and purified-distance source
--   claims [Tomamichel2015FiniteResources, metric.tex:390-416] and
--   [Tomamichel2015FiniteResources, metric.tex:512-513].
--
--   The API is intentionally infrastructure-only: smooth min/max duality and AEP
--   inequalities live in downstream information-theoretic modules. ## Hat extension to a normalized failure register ## Trace-nonincreasing CP maps
--
--   A finite-dimensional subnormalized density state. The trace of a subnormalized state is nonnegative. The trace of a subnormalized state is real.
-- source:
--   https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/States/Subnormalized.lean

import Definitions.hex_b7.hex_24.Def_QIT_Channels_Diamond
import Definitions.hex_40.hex_ea.Def_QIT_States_Geometry_Fidelity
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.NNReal.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Topology.Instances.Matrix
import Mathlib.Data.Fintype.Basic

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/









/-!
# Subnormalized finite-dimensional states

This module provides the finite-dimensional subnormalized-state carrier needed
by the smooth-entropy, AEP, and decoupling proof routes. A subnormalized state is
a positive semidefinite matrix with trace at most one. The metric layer below
follows the registered generalized-fidelity and purified-distance source
claims [Tomamichel2015FiniteResources, metric.tex:390-416] and
[Tomamichel2015FiniteResources, metric.tex:512-513].

The API is intentionally infrastructure-only: smooth min/max duality and AEP
inequalities live in downstream information-theoretic modules.
-/


open scoped ComplexOrder MatrixOrder

open Matrix

namespace QIT

universe u v

noncomputable section

/-- A finite-dimensional subnormalized density state. -/
structure SubnormalizedState (a : Type u) [Fintype a] [DecidableEq a] where
  matrix : CMatrix a
  pos : matrix.PosSemidef
  trace_le_one : matrix.trace.re ≤ 1

namespace SubnormalizedState

variable {a : Type u} {b : Type v}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]





/-- The trace of a subnormalized state is nonnegative. -/
theorem trace_nonneg (ρ : SubnormalizedState a) : 0 ≤ ρ.matrix.trace.re :=
  (Matrix.PosSemidef.trace_nonneg ρ.pos).1

/-- The trace of a subnormalized state is real. -/
theorem trace_im_zero (ρ : SubnormalizedState a) : ρ.matrix.trace.im = 0 :=
  (Matrix.PosSemidef.trace_nonneg ρ.pos).2.symm





/-- Normalize a nonzero subnormalized state by dividing by its trace. -/
def normalize (ρ : SubnormalizedState a) (htr : ρ.matrix.trace.re ≠ 0) : State a where
  matrix := (ρ.matrix.trace.re)⁻¹ • ρ.matrix
  pos := Matrix.PosSemidef.smul ρ.pos (inv_nonneg.mpr ρ.trace_nonneg)
  trace_eq_one := by
    rw [Matrix.trace_smul]
    apply Complex.ext
    · simp [Complex.real_smul, htr]
    · simp [Complex.real_smul, ρ.trace_im_zero]

@[simp]
theorem normalize_matrix (ρ : SubnormalizedState a) (htr : ρ.matrix.trace.re ≠ 0) :
    (ρ.normalize htr).matrix = (ρ.matrix.trace.re)⁻¹ • ρ.matrix :=
  rfl







/-- Marginal subnormalized state on the first subsystem. -/
def marginalA (ρ : SubnormalizedState (Prod a b)) : SubnormalizedState a where
  matrix := partialTraceB (a := a) (b := b) ρ.matrix
  pos := partialTraceB_posSemidef ρ.pos
  trace_le_one := by
    rw [partialTraceB_trace]
    exact ρ.trace_le_one

/-- Marginal subnormalized state on the second subsystem. -/
def marginalB (ρ : SubnormalizedState (Prod a b)) : SubnormalizedState b where
  matrix := partialTraceA (a := a) (b := b) ρ.matrix
  pos := partialTraceA_posSemidef ρ.pos
  trace_le_one := by
    rw [partialTraceA_trace]
    exact ρ.trace_le_one

@[simp]
theorem marginalA_matrix (ρ : SubnormalizedState (Prod a b)) :
    ρ.marginalA.matrix = partialTraceB (a := a) (b := b) ρ.matrix := rfl

@[simp]
theorem marginalB_matrix (ρ : SubnormalizedState (Prod a b)) :
    ρ.marginalB.matrix = partialTraceA (a := a) (b := b) ρ.matrix := rfl

/-- Generalized fidelity for finite-dimensional subnormalized states, following
the squared convention used by the Tomamichel purified-distance route. -/
def generalizedFidelity (ρ σ : SubnormalizedState a) : ℝ :=
  (traceNorm (psdSqrt ρ.matrix * psdSqrt σ.matrix) +
    Real.sqrt ((1 - ρ.matrix.trace.re) * (1 - σ.matrix.trace.re))) ^ 2

@[simp]
theorem generalizedFidelity_eq (ρ σ : SubnormalizedState a) :
    ρ.generalizedFidelity σ =
      (traceNorm (psdSqrt ρ.matrix * psdSqrt σ.matrix) +
        Real.sqrt ((1 - ρ.matrix.trace.re) * (1 - σ.matrix.trace.re))) ^ 2 :=
  rfl

/-- Purified distance for finite-dimensional subnormalized states,
`P(ρ,σ) = sqrt(1 - F_*(ρ,σ))`. -/
def purifiedDistance (ρ σ : SubnormalizedState a) : ℝ :=
  Real.sqrt (1 - ρ.generalizedFidelity σ)

@[simp]
theorem purifiedDistance_eq (ρ σ : SubnormalizedState a) :
    ρ.purifiedDistance σ = Real.sqrt (1 - ρ.generalizedFidelity σ) :=
  rfl

/-- Closed purified-distance epsilon ball around a subnormalized state. -/
def purifiedBall (ρ : SubnormalizedState a) (ε : ℝ) (σ : SubnormalizedState a) : Prop :=
  ρ.purifiedDistance σ ≤ ε

@[simp]
theorem purifiedBall_eq (ρ σ : SubnormalizedState a) (ε : ℝ) :
    ρ.purifiedBall ε σ ↔ ρ.purifiedDistance σ ≤ ε :=
  Iff.rfl



/-! ## Hat extension to a normalized failure register -/

/-- Failure weight added by the hat extension, `1 - Tr ρ`. -/
def hatFailureMass (ρ : SubnormalizedState a) : ℝ :=
  1 - ρ.matrix.trace.re

theorem hatFailureMass_nonneg (ρ : SubnormalizedState a) :
    0 ≤ ρ.hatFailureMass := by
  dsimp [hatFailureMass]
  exact sub_nonneg.mpr ρ.trace_le_one



/-- The one-dimensional failure block used by the hat extension. -/
def hatFailureBlock (ρ : SubnormalizedState a) : CMatrix PUnit :=
  fun _ _ => ((ρ.hatFailureMass : ℝ) : ℂ)

theorem hatFailureBlock_pos (ρ : SubnormalizedState a) :
    ρ.hatFailureBlock.PosSemidef := by
  have hdiag :
      ρ.hatFailureBlock =
        Matrix.diagonal (fun _ : PUnit => ((ρ.hatFailureMass : ℝ) : ℂ)) := by
    ext i j
    cases i
    cases j
    simp [hatFailureBlock, Matrix.diagonal]
  rw [hdiag]
  exact Matrix.PosSemidef.diagonal fun _ =>
    Complex.nonneg_iff.mpr ⟨ρ.hatFailureMass_nonneg, by simp⟩

/-- The block-diagonal matrix `ρ ⊕ (1 - Tr ρ)` on a one-dimensional failure
register plus the original system.  The failure register is the `Sum.inl`
summand; the original system is the `Sum.inr` summand. -/
def hatExtensionMatrix (ρ : SubnormalizedState a) : CMatrix (Sum PUnit a) :=
  Matrix.fromBlocks ρ.hatFailureBlock 0 0 ρ.matrix

@[simp]
theorem hatExtensionMatrix_fail_fail (ρ : SubnormalizedState a) (i j : PUnit) :
    ρ.hatExtensionMatrix (Sum.inl i) (Sum.inl j) =
      ((ρ.hatFailureMass : ℝ) : ℂ) :=
  rfl

@[simp]
theorem hatExtensionMatrix_fail_state (ρ : SubnormalizedState a) (i : PUnit) (j : a) :
    ρ.hatExtensionMatrix (Sum.inl i) (Sum.inr j) = 0 := by
  simp [hatExtensionMatrix]

@[simp]
theorem hatExtensionMatrix_state_fail (ρ : SubnormalizedState a) (i : a) (j : PUnit) :
    ρ.hatExtensionMatrix (Sum.inr i) (Sum.inl j) = 0 := by
  simp [hatExtensionMatrix]

@[simp]
theorem hatExtensionMatrix_state_state (ρ : SubnormalizedState a) (i j : a) :
    ρ.hatExtensionMatrix (Sum.inr i) (Sum.inr j) = ρ.matrix i j :=
  rfl

theorem hatExtensionMatrix_pos (ρ : SubnormalizedState a) :
    ρ.hatExtensionMatrix.PosSemidef := by
  classical
  exact Matrix.fromBlocks_diagonal_posSemidef ρ.hatFailureBlock_pos ρ.pos

theorem hatExtensionMatrix_trace (ρ : SubnormalizedState a) :
    ρ.hatExtensionMatrix.trace = 1 := by
  classical
  rw [hatExtensionMatrix, Matrix.trace_fromBlocks_diagonal]
  have hfail_trace :
      ρ.hatFailureBlock.trace = ((ρ.hatFailureMass : ℝ) : ℂ) := by
    simp [hatFailureBlock, Matrix.trace]
  rw [hfail_trace]
  apply Complex.ext
  · simp [hatFailureMass]
  · simp [ρ.trace_im_zero]

/-- Hat extension of a subnormalized state to a normalized state by adjoining a
one-dimensional failure register with weight `1 - Tr ρ`.  This is the finite
Lean version of Tomamichel's block-diagonal `ρ̂ = ρ ⊕ (1 - Tr ρ)` construction
from `metric.tex`, lines 246-248 and 414-416. -/
def hatExtension (ρ : SubnormalizedState a) : State (Sum PUnit a) where
  matrix := ρ.hatExtensionMatrix
  pos := ρ.hatExtensionMatrix_pos
  trace_eq_one := ρ.hatExtensionMatrix_trace

@[simp]
theorem hatExtension_matrix (ρ : SubnormalizedState a) :
    ρ.hatExtension.matrix = ρ.hatExtensionMatrix :=
  rfl









/-! ## Trace-nonincreasing CP maps -/

/-- Apply a trace-nonincreasing completely positive matrix map to a
subnormalized state. -/
def applyTraceNonincreasingCP (ρ : SubnormalizedState a) (Φ : MatrixMap a b)
    (hΦ : MatrixMap.TraceNonincreasingCP Φ) : SubnormalizedState b where
  matrix := Φ ρ.matrix
  pos := hΦ.mapsPositive ρ.matrix ρ.pos
  trace_le_one := le_trans (hΦ.traceNonincreasing ρ.matrix ρ.pos) ρ.trace_le_one

@[simp]
theorem applyTraceNonincreasingCP_matrix (ρ : SubnormalizedState a)
    (Φ : MatrixMap a b) (hΦ : MatrixMap.TraceNonincreasingCP Φ) :
    (ρ.applyTraceNonincreasingCP Φ hΦ).matrix = Φ ρ.matrix :=
  rfl



end SubnormalizedState

namespace State

variable {a : Type u} [Fintype a] [DecidableEq a]

/-- View a normalized density state as a subnormalized state. -/
def toSubnormalized (ρ : State a) : SubnormalizedState a where
  matrix := ρ.matrix
  pos := ρ.pos
  trace_le_one := by
    rw [ρ.trace_eq_one]
    norm_num

@[simp]
theorem toSubnormalized_matrix (ρ : State a) :
    ρ.toSubnormalized.matrix = ρ.matrix := rfl

@[simp]
theorem toSubnormalized_trace (ρ : State a) :
    ρ.toSubnormalized.matrix.trace = 1 :=
  ρ.trace_eq_one

end State



namespace SubnormalizedState

variable {a : Type u} [Fintype a] [DecidableEq a]





end SubnormalizedState

end

end QIT


