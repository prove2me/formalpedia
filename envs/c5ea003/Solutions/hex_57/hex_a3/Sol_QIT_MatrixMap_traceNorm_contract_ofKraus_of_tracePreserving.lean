-- Prove2me | solution 1 for QIT.MatrixMap.traceNorm_contract_ofKraus_of_tracePreserving
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:45:40.59247+00:00
-- url     : https://prove2.me/submissions/1170ae46-1602-41dd-b45c-03b0cc9d8374

import Definitions.hex_8c.hex_4b.Def_QIT_Information_Renyi_RenyiDPI_Domain
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.NNReal.Basic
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
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Data.Fintype.Basic
import Theorems.hex_bb.hex_0e.Thm_QIT_MatrixMap_krausAdjoint_conjTranspose_mul_self_le_of_krausAdjoint_one
import Theorems.hex_4c.hex_98.Thm_QIT_traceNorm_variational_contraction_abs_trace_le
import Theorems.hex_4a.hex_ff.Thm_QIT_traceNorm_variational_exists_unitary_abs_trace

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/





/-!
# Matrix maps

Finite-dimensional linear maps between matrix spaces. The Choi matrix is the
finite-dimensional representation used to state complete positivity, following
the finite-resource Choi characterization and inverse formula
[Tomamichel2015FiniteResources, prelim.tex:915-931].
-/


open scoped ComplexOrder MatrixOrder

namespace QIT

universe u v w x y

noncomputable section

variable {a : Type u} {b : Type v}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]



namespace MatrixMap

















































section KrausKadison

variable {κ : Type w} [Fintype κ] [DecidableEq κ]





















/-- Kadison-Schwarz inequality for trace-preserving Kraus maps, stated from
the Schrödinger-picture trace-preservation hypothesis. -/
theorem krausAdjoint_conjTranspose_mul_self_le_of_tracePreserving
    (K : κ → Matrix b a ℂ) (hTP : IsTracePreserving (ofKraus K))
    (E : CMatrix b) :
    Matrix.conjTranspose (krausAdjoint K E) * krausAdjoint K E ≤
      krausAdjoint K (Matrix.conjTranspose E * E) :=
  krausAdjoint_conjTranspose_mul_self_le_of_krausAdjoint_one K
    (krausAdjoint_one_of_tracePreserving K hTP) E







end KrausKadison











variable {c : Type w}
variable [Fintype c] [DecidableEq c]







variable {c : Type w} {d : Type x}
variable [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]













end MatrixMap

end

end QIT



/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/
















/-!
# Sandwiched Renyi DPI domain support

Finite/PSD domain APIs, interpolation kernels, MatrixMap support, classical
finite-channel power inequalities, and dual-parameter algebra.
-/



open scoped ComplexOrder MatrixOrder NNReal

open Matrix

open QIT

universe u v w



variable {a : Type u} {b : Type v} {c : Type w}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable [Fintype c] [DecidableEq c]

section ComplexInterpolation











end ComplexInterpolation



































open QIT
open QIT.MatrixMap

section L2OperatorEndpoint

open scoped Matrix.Norms.L2Operator





















end L2OperatorEndpoint

theorem solution
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (K : κ → Matrix b a ℂ)
    (hTP : MatrixMap.IsTracePreserving (MatrixMap.ofKraus K))
    (X : CMatrix a) :
    traceNorm ((MatrixMap.ofKraus K) X) ≤ traceNorm X := by
  classical
  obtain ⟨U, hU⟩ :=
    traceNorm_variational_exists_unitary_abs_trace ((MatrixMap.ofKraus K) X)
  rw [← hU]
  have hdual := MatrixMap.ofKraus_trace_duality K X (U : CMatrix b)
  rw [hdual]
  refine traceNorm_variational_contraction_abs_trace_le X
    (MatrixMap.krausAdjoint K (U : CMatrix b)) ?_
  have hUstarU :
      Matrix.conjTranspose (U : CMatrix b) * (U : CMatrix b) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      (Unitary.coe_star_mul_self U : star (U : CMatrix b) * (U : CMatrix b) = 1)
  have hKS :=
    MatrixMap.krausAdjoint_conjTranspose_mul_self_le_of_tracePreserving
      K hTP (U : CMatrix b)
  have hone : MatrixMap.krausAdjoint K (1 : CMatrix b) = (1 : CMatrix a) :=
    MatrixMap.krausAdjoint_one_of_tracePreserving K hTP
  simpa [hUstarU, hone] using hKS
