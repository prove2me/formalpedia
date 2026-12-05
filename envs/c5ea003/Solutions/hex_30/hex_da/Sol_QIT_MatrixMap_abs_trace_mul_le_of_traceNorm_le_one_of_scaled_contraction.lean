-- Prove2me | solution 1 for QIT.MatrixMap.abs_trace_mul_le_of_traceNorm_le_one_of_scaled_contraction
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:45:33.160654+00:00
-- url     : https://prove2.me/submissions/8ff71368-9ae5-4936-987b-29e590c5bc6c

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
import Theorems.hex_4c.hex_98.Thm_QIT_traceNorm_variational_contraction_abs_trace_le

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

namespace QIT

universe u v w

noncomputable section

variable {a : Type u} {b : Type v} {c : Type w}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable [Fintype c] [DecidableEq c]

section ComplexInterpolation











end ComplexInterpolation



































namespace MatrixMap

section L2OperatorEndpoint

open scoped Matrix.Norms.L2Operator





















end L2OperatorEndpoint











/-- Trace pairing with a contraction is bounded by the trace norm of the other
factor. -/
theorem abs_trace_mul_le_of_traceNorm_le_of_contraction
    (Y W : CMatrix a) {C : ℝ}
    (hY : traceNorm Y ≤ C)
    (hW : Matrix.conjTranspose W * W ≤ 1) :
    Complex.abs ((W * Y).trace) ≤ C := by
  have hcycle : (W * Y).trace = (Y * W).trace := by
    rw [Matrix.trace_mul_comm]
  calc
    Complex.abs ((W * Y).trace) = Complex.abs ((Y * W).trace) := by rw [hcycle]
    _ ≤ traceNorm Y := traceNorm_variational_contraction_abs_trace_le Y W hW
    _ ≤ C := hY









end MatrixMap

section ClassicalPower

variable {ι : Type*} [Fintype ι]















end ClassicalPower

namespace Classical









end Classical

namespace State

























end State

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
    (Y W : CMatrix a) {C : ℝ} (hCpos : 0 < C)
    (hY : traceNorm Y ≤ 1)
    (hW : Matrix.conjTranspose (((C : ℂ)⁻¹) • W) *
        (((C : ℂ)⁻¹) • W) ≤ 1) :
    Complex.abs ((W * Y).trace) ≤ C := by
  let W' : CMatrix a := ((C : ℂ)⁻¹) • W
  have hW_eq : W = (C : ℂ) • W' := by
    ext i j
    have hCne : (C : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hCpos
    simp [W', Matrix.smul_apply, hCne]
  have hpair : Complex.abs ((W' * Y).trace) ≤ 1 :=
    abs_trace_mul_le_of_traceNorm_le_of_contraction Y W' hY (by simpa [W'] using hW)
  have htrace : (W * Y).trace = (C : ℂ) * (W' * Y).trace := by
    rw [hW_eq]
    simp [Matrix.trace_smul]
  have hnormC : ‖(C : ℂ)‖ = C := by
    rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hCpos)]
  calc
    Complex.abs ((W * Y).trace) =
        ‖(C : ℂ) * (W' * Y).trace‖ := by rw [htrace]
    _ = C * Complex.abs ((W' * Y).trace) := by
          rw [norm_mul, hnormC]
    _ ≤ C * 1 := mul_le_mul_of_nonneg_left hpair (le_of_lt hCpos)
    _ = C := by ring
