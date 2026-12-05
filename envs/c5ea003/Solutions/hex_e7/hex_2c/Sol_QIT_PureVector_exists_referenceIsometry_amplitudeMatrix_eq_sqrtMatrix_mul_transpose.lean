-- Prove2me | solution 1 for QIT.PureVector.exists_referenceIsometry_amplitudeMatrix_eq_sqrtMatrix_mul_transpose
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:31:16.502004+00:00
-- url     : https://prove2.me/submissions/7862a7b4-2862-4191-9778-654cb03648b4

import Definitions.hex_28.hex_df.Def_QIT_States_Purification_Uhlmann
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
import Theorems.hex_75.hex_d6.Thm_QIT_ReferenceIsometry_exists_eq_mul_transpose_of_mul_conjTranspose_eq

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/





/-!
# Amplitude Gram matrices for purifications

This module exposes the target-side matrix view used by the purification
equivalence route registered from [Wilde2011Qst, qit-notes.tex:10320-10338]
and [Gour2024Resources, BookQRT.tex:2051-2069].  For a pure vector on
`Prod r a`, the reference system is the first factor.  The amplitude matrix
therefore has target rows and reference columns, so tracing out the reference
factor yields `A * Aᴴ`.
-/


open scoped ComplexOrder MatrixOrder
open Matrix

namespace QIT

universe u v w

noncomputable section

namespace PureVector

variable {r : Type u} {a : Type v}
variable [Fintype r] [DecidableEq r] [Fintype a] [DecidableEq a]





/-- Tracing out the reference factor of a rank-one pure state gives the
target-side amplitude Gram matrix. -/
theorem partialTraceA_rankOneMatrix_eq_amplitudeMatrix_mul_conjTranspose
    (Ψ : PureVector (Prod r a)) :
    partialTraceA (a := r) (b := a) (rankOneMatrix Ψ.amp) =
      Ψ.amplitudeMatrix * Matrix.conjTranspose Ψ.amplitudeMatrix := by
  ext x y
  simp [partialTraceA, rankOneMatrix_apply, amplitudeMatrix, Matrix.mul_apply]

/-- A purification predicate identifies the target-side amplitude Gram matrix
with the purified state's density matrix. -/
theorem purifies_amplitudeMatrix_mul_conjTranspose_eq
    {Ψ : PureVector (Prod r a)} {ρ : State a} (h : Ψ.Purifies ρ) :
    Ψ.amplitudeMatrix * Matrix.conjTranspose Ψ.amplitudeMatrix = ρ.matrix := by
  rw [← h]
  rw [PureVector.state_matrix]
  rw [partialTraceA_rankOneMatrix_eq_amplitudeMatrix_mul_conjTranspose]



end PureVector

end

end QIT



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

open QIT

universe u
universe v
universe w



namespace QIT.ReferenceIsometry

variable {r₁ : Type u} {r₂ : Type v} {a : Type*}
variable [Fintype r₁] [DecidableEq r₁]
variable [Fintype r₂] [DecidableEq r₂]
variable [Fintype a] [DecidableEq a]





end QIT.ReferenceIsometry

namespace QIT.MatrixMap

variable {κ : Type w}
variable [Fintype κ] [DecidableEq κ]
variable {a : Type u} {b : Type v}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]







end QIT.MatrixMap

namespace QIT.State

variable {a : Type u} [Fintype a] [DecidableEq a]







end QIT.State

open QIT
open QIT.PureVector

variable {r : Type v} {a : Type u}
variable [Fintype r] [DecidableEq r] [Fintype a] [DecidableEq a]

theorem solution
    {Ψ : PureVector (Prod r a)} {ρ : State a}
    (hΨ : Ψ.Purifies ρ) (hcard : Fintype.card a ≤ Fintype.card r) :
    ∃ V : ReferenceIsometry a r,
      Ψ.amplitudeMatrix = ρ.sqrtMatrix * Matrix.transpose V.matrix := by
  classical
  have hGram :
      ρ.sqrtMatrix * Matrix.conjTranspose ρ.sqrtMatrix =
        Ψ.amplitudeMatrix * Matrix.conjTranspose Ψ.amplitudeMatrix := by
    calc
      ρ.sqrtMatrix * Matrix.conjTranspose ρ.sqrtMatrix = ρ.sqrtMatrix * ρ.sqrtMatrix := by
        rw [ρ.sqrtMatrix_isHermitian.eq]
      _ = ρ.matrix := ρ.sqrtMatrix_mul_self
      _ = Ψ.amplitudeMatrix * Matrix.conjTranspose Ψ.amplitudeMatrix := by
        rw [← purifies_amplitudeMatrix_mul_conjTranspose_eq hΨ]
  exact ReferenceIsometry.exists_eq_mul_transpose_of_mul_conjTranspose_eq
    ρ.sqrtMatrix Ψ.amplitudeMatrix hGram hcard
