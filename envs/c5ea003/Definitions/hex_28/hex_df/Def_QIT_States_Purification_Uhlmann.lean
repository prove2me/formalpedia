-- Prove2me | Definitions.hex_28.hex_df.Def_QIT_States_Purification_Uhlmann
-- name    : QIT_States_Purification_Uhlmann
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T02:02:09.732644+00:00
-- url     : https://prove2.me/theorems/28dfad85-827a-5553-a6cb-eb5f67a90766
-- title:
--   Uhlmann theorem for canonical purifications
-- statement:
--   This module proves the canonical-purification Uhlmann route registered from
--   [Wilde2011Qst, qit-notes.tex:15060-15093] and the overlap-to-trace calculation
--   from [Wilde2011Qst, qit-notes.tex:15114-15127].  It uses the local
--   `State.squaredFidelity` convention and the trace-norm variational bridge from
--   `QIT.States.TraceNorm.Variational`.
--
--   Stinespring isometry associated to a trace-preserving Kraus family. Tracing the Stinespring environment recovers the original Kraus map. Build a pure vector from an amplitude matrix whose Gram trace is one.  The matrix is indexed by target rows and reference columns, matching `PureVector.amplitudeMatrix`.
-- source:
--   https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/States/Purification/Uhlmann.lean

import Definitions.hex_7e.hex_01.Def_QIT_Core_Channel
import Definitions.hex_40.hex_ea.Def_QIT_States_Geometry_Fidelity
import Definitions.hex_24.hex_b4.Def_QIT_States_Purification_Canonical
import Definitions.hex_6f.hex_d6.Def_QIT_States_TraceNorm_Variational
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Lagrange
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
# Uhlmann theorem for canonical purifications

This module proves the canonical-purification Uhlmann route registered from
[Wilde2011Qst, qit-notes.tex:15060-15093] and the overlap-to-trace calculation
from [Wilde2011Qst, qit-notes.tex:15114-15127].  It uses the local
`State.squaredFidelity` convention and the trace-norm variational bridge from
`QIT.States.TraceNorm.Variational`.
-/


open scoped ComplexOrder MatrixOrder

namespace QIT

universe u
universe v
universe w

noncomputable section

namespace ReferenceIsometry

variable {r₁ : Type u} {r₂ : Type v} {a : Type*}
variable [Fintype r₁] [DecidableEq r₁]
variable [Fintype r₂] [DecidableEq r₂]
variable [Fintype a] [DecidableEq a]





end ReferenceIsometry

namespace MatrixMap

variable {κ : Type w}
variable [Fintype κ] [DecidableEq κ]
variable {a : Type u} {b : Type v}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- Stinespring isometry associated to a trace-preserving Kraus family. -/
def krausStinespringIsometry (K : κ → Matrix b a ℂ)
    (hTP : IsTracePreserving (ofKraus K)) : ReferenceIsometry a (Prod b κ) where
  matrix := fun yx x => K yx.2 yx.1 x
  isometry := by
    have hone := krausAdjoint_one_of_tracePreserving K hTP
    ext i j
    have hentry := congrFun (congrFun hone i) j
    simp only [krausAdjoint, Matrix.sum_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.one_apply] at hentry
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    simpa [mul_comm] using hentry

/-- Tracing the Stinespring environment recovers the original Kraus map. -/
theorem partialTraceB_krausStinespringIsometry
    (K : κ → Matrix b a ℂ) (hTP : IsTracePreserving (ofKraus K)) (X : CMatrix a) :
    partialTraceB (a := b) (b := κ)
      ((krausStinespringIsometry K hTP).matrix * X *
        Matrix.conjTranspose (krausStinespringIsometry K hTP).matrix) =
      ofKraus K X := by
  ext y y'
  simp [partialTraceB, ofKraus, krausStinespringIsometry, Matrix.sum_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul, mul_assoc]



end MatrixMap

namespace State

variable {a : Type u} [Fintype a] [DecidableEq a]







end State

namespace PureVector

variable {r : Type v} {a : Type u}
variable [Fintype r] [DecidableEq r] [Fintype a] [DecidableEq a]









def marginalAReferenceEquiv (r a b : Type*) :
    Prod r (Prod a b) ≃ Prod (Prod r b) a where
  toFun x := ((x.1, x.2.2), x.2.1)
  invFun x := (x.1.1, (x.2, x.1.2))
  left_inv x := by
    cases x with
    | mk i xb =>
      cases xb
      rfl
  right_inv x := by
    cases x with
    | mk ib j =>
      cases ib
      rfl



















/-- Build a pure vector from an amplitude matrix whose Gram trace is one.

The matrix is indexed by target rows and reference columns, matching
`PureVector.amplitudeMatrix`. -/
def ofAmplitudeMatrix {r : Type u} {α : Type v}
    [Fintype r] [DecidableEq r] [Fintype α] [DecidableEq α]
    (A : Matrix α r ℂ) (htrace : (A * Matrix.conjTranspose A).trace = 1) :
    PureVector (Prod r α) where
  amp := fun x => A x.2 x.1
  trace_rankOne_eq_one := by
    classical
    calc
      (rankOneMatrix (fun x : Prod r α => A x.2 x.1)).trace =
          ∑ x : Prod r α, A x.2 x.1 * star (A x.2 x.1) := by
            simp [Matrix.trace, rankOneMatrix_apply]
      _ = ∑ i : α, ∑ j : r, A i j * star (A i j) := by
            rw [Fintype.sum_prod_type]
            rw [Finset.sum_comm]
      _ = (A * Matrix.conjTranspose A).trace := by
            simp [Matrix.trace, Matrix.mul_apply, Matrix.conjTranspose_apply]
      _ = 1 := htrace

@[simp]
theorem ofAmplitudeMatrix_amplitudeMatrix {r : Type u} {α : Type v}
    [Fintype r] [DecidableEq r] [Fintype α] [DecidableEq α]
    (A : Matrix α r ℂ) (htrace : (A * Matrix.conjTranspose A).trace = 1) :
    (ofAmplitudeMatrix A htrace).amplitudeMatrix = A := by
  ext x i
  rfl





end PureVector

namespace ReferenceIsometry

variable {r₁ : Type u} {r₂ : Type v} {a : Type w}
variable [Fintype r₁] [DecidableEq r₁] [Fintype r₂] [DecidableEq r₂]
variable [Fintype a] [DecidableEq a]



end ReferenceIsometry

namespace State

variable {r : Type v}
variable [Fintype r] [DecidableEq r]
variable {a : Type u}
variable [Fintype a] [DecidableEq a]



variable {a : Type u} {b : Type v}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]











end State

end

end QIT


