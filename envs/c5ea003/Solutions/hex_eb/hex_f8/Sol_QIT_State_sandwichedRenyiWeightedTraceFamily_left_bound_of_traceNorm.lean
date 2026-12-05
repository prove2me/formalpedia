-- Prove2me | solution 1 for QIT.State.sandwichedRenyiWeightedTraceFamily_left_bound_of_traceNorm
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:46:24.030905+00:00
-- url     : https://prove2.me/submissions/d13e1df1-a5c4-484b-8dea-3088cbb676e4

import Definitions.hex_65.hex_05.Def_QIT_Information_Renyi_RenyiDPI_HighAlpha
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
import Theorems.hex_a2.hex_cf.Thm_QIT_MatrixMap_cMatrix_contraction_mul
import Theorems.hex_57.hex_a3.Thm_QIT_MatrixMap_traceNorm_contract_ofKraus_of_tracePreserving
import Theorems.hex_d8.hex_2f.Thm_QIT_MatrixMap_traceNorm_isometry_mul_le
import Theorems.hex_99.hex_4a.Thm_QIT_MatrixMap_traceNorm_mul_contraction_le
import Theorems.hex_4c.hex_98.Thm_QIT_traceNorm_variational_contraction_abs_trace_le
namespace QIT.RenyiDPI.Statement
end QIT.RenyiDPI.Statement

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







/-- Two-sided multiplication by left isometry and right contraction does not
increase the trace norm. -/
theorem traceNorm_isometry_mul_contraction_mul_le
    (L M R : CMatrix a)
    (hL : Matrix.conjTranspose L * L = 1)
    (hR : Matrix.conjTranspose R * R ≤ 1) :
    traceNorm (L * M * R) ≤ traceNorm M := by
  exact (traceNorm_mul_contraction_le (L * M) R hR).trans
    (traceNorm_isometry_mul_le L M hL)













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
# High-alpha sandwiched Renyi DPI support

Beigi/rotated-Kraus high-alpha route, endpoint support, and `one_lt` channel
DPI reductions.
-/



open scoped ComplexOrder MatrixOrder NNReal

open Matrix

open QIT

universe u v w



variable {a : Type u} {b : Type v} {c : Type w}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable [Fintype c] [DecidableEq c]

open QIT
open QIT.State

open RenyiDPI.Statement

theorem solution
    (σ : State a) (hσ : σ.matrix.PosDef)
    (τ : State b) (hτ : τ.matrix.PosDef)
    {κ : Type*} [Fintype κ] [DecidableEq κ] (K : κ → Matrix b a ℂ)
    (hTP : MatrixMap.IsTracePreserving (MatrixMap.ofKraus K))
    (Apath : ℂ → CMatrix a) (Bpath : ℂ → CMatrix b)
    (C : ℝ) (z : ℂ)
    (hS : Matrix.conjTranspose (cMatrixPosDefComplexPower σ.matrix hσ (-z)) *
        cMatrixPosDefComplexPower σ.matrix hσ (-z) = 1)
    (hT : Matrix.conjTranspose (cMatrixPosDefComplexPower τ.matrix hτ z) *
        cMatrixPosDefComplexPower τ.matrix hτ z = 1)
    (hB : Matrix.conjTranspose (Bpath z) * Bpath z ≤ 1)
    (hA : traceNorm (Apath z) ≤ C) :
    ‖sandwichedRenyiWeightedTraceFamily σ hσ τ hτ K Apath Bpath z‖ ≤ C := by
  let T : CMatrix b := cMatrixPosDefComplexPower τ.matrix hτ z
  let S : CMatrix a := cMatrixPosDefComplexPower σ.matrix hσ (-z)
  let X : CMatrix a := Apath z
  let Y : CMatrix b := Bpath z
  let M : CMatrix b := MatrixMap.ofKraus K (S * X * S)
  have hS' : Matrix.conjTranspose S * S = 1 := by simpa [S] using hS
  have hT' : Matrix.conjTranspose T * T = 1 := by simpa [T] using hT
  have hTle : Matrix.conjTranspose T * T ≤ 1 := by rw [hT']
  have hY : Matrix.conjTranspose Y * Y ≤ 1 := by simpa [Y] using hB
  have hYT : Matrix.conjTranspose (Y * T) * (Y * T) ≤ 1 :=
    MatrixMap.cMatrix_contraction_mul Y T hY hTle
  have hW : Matrix.conjTranspose (T * Y * T) * (T * Y * T) ≤ 1 := by
    simpa [Matrix.mul_assoc] using
      MatrixMap.cMatrix_contraction_mul T (Y * T) hTle hYT
  have htrace :
      sandwichedRenyiWeightedTraceFamily σ hσ τ hτ K Apath Bpath z =
        (M * (T * Y * T)).trace := by
    unfold sandwichedRenyiWeightedTraceFamily sandwichedRenyiWeightedMapComplex
    change ((T * MatrixMap.ofKraus K (S * X * S) * T) * Y).trace =
      (M * (T * Y * T)).trace
    calc
      ((T * MatrixMap.ofKraus K (S * X * S) * T) * Y).trace =
          (T * (M * T * Y)).trace := by simp [M, Matrix.mul_assoc]
      _ = ((M * T * Y) * T).trace := by rw [Matrix.trace_mul_comm]
      _ = (M * (T * Y * T)).trace := by simp [Matrix.mul_assoc]
  have hpair :
      ‖(M * (T * Y * T)).trace‖ ≤ traceNorm M := by
    simpa using traceNorm_variational_contraction_abs_trace_le M (T * Y * T) hW
  have hkraus : traceNorm M ≤ traceNorm (S * X * S) := by
    simpa [M] using MatrixMap.traceNorm_contract_ofKraus_of_tracePreserving
      K hTP (S * X * S)
  have hSX : traceNorm (S * X * S) ≤ traceNorm X :=
    MatrixMap.traceNorm_isometry_mul_contraction_mul_le S X S hS' (by rw [hS'])
  calc
    ‖sandwichedRenyiWeightedTraceFamily σ hσ τ hτ K Apath Bpath z‖ =
        ‖(M * (T * Y * T)).trace‖ := by rw [htrace]
    _ ≤ traceNorm M := hpair
    _ ≤ traceNorm (S * X * S) := hkraus
    _ ≤ traceNorm X := hSX
    _ ≤ C := by simpa [X] using hA
