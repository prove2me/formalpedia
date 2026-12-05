-- Prove2me | solution 1 for QIT.MatrixMap.traceNorm_complex_smul_le
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:47:21.268027+00:00
-- url     : https://prove2.me/submissions/1bca68f8-6b13-49e0-b972-4d7a59a733ff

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
import Theorems.hex_4a.hex_ff.Thm_QIT_traceNorm_variational_exists_unitary_abs_trace
import Theorems.hex_96.hex_16.Thm_QIT_traceNorm_variational_unitary_abs_trace_le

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

theorem solution (c : ℂ) (M : CMatrix a) :
    traceNorm (c • M) ≤ ‖c‖ * traceNorm M := by
  classical
  obtain ⟨U, hU⟩ := traceNorm_variational_exists_unitary_abs_trace (c • M)
  rw [← hU]
  have htrace :
      (((c • M) * (U : CMatrix a)).trace) =
        c * ((M * (U : CMatrix a)).trace) := by
    simp [Matrix.trace_smul]
  have habs :
      Complex.abs (c * ((M * (U : CMatrix a)).trace)) =
        ‖c‖ * Complex.abs ((M * (U : CMatrix a)).trace) := by
    simp [Complex.abs]
  calc
    Complex.abs (((c • M) * (U : CMatrix a)).trace) =
        ‖c‖ * Complex.abs ((M * (U : CMatrix a)).trace) := by
          rw [htrace, habs]
    _ ≤ ‖c‖ * traceNorm M :=
        mul_le_mul_of_nonneg_left
          (traceNorm_variational_unitary_abs_trace_le M U) (norm_nonneg c)
